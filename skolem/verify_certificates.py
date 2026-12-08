#!/usr/bin/env python3
"""verify_certificates.py - verificateur INDEPENDANT du banc Skolem p-adique.

Python stdlib pure, entiers uniquement (aucun flottant, aucun import du generateur).
Relit chaque certificat de skolem_bench.jsonl et revalide :
  (a) chaque zero annonce (naturel ou negatif) donne exactement u(n) = 0 ; la liste
      annoncee egale l'ensemble des zeros reels sur [0, N_SEARCH] et [-NEG_SEARCH, -1],
      et il n'existe aucun autre zero sur [-EXT, EXT] (crible modulaire + test exact) ;
  (b) condition de convergence : p premier, p ne divise pas a_k, M^L = I mod p^e
      (e = 1 si p impair, e = 2 si p = 2) ;
  (c) pavage : chaque classe r mod L est soit vide par u(r) != 0 mod p^e, soit couverte
      par un arbre de disques (n0, S = L p^t) dont les feuilles sont recalculees ;
      pour chaque feuille le degre de Strassmann N est recalcule (log p-adique de M^S,
      coefficients c_j pour j <= J, queue j > J de valuation >= K par la borne
      monotone j*E - floor((j-1)/(p-1))) et doit egaler le nombre de zeros entiers
      verifies du disque ;
  (d) controle de non-regression : Berstel u_{n+3} = 2u_{n+2} - 4u_{n+1} + 4u_n
      (zeros 0,1,4,6,13,52) doit etre certifie avec exactement ces zeros, et
      une batterie de certificats mutes doit etre REJETEE (selftest).

Calcul independant du generateur : puissances de x modulo chi(x) (anneau
(Z/m)[x]/(chi)) au lieu de puissances de la matrice compagnon.

Usage : python verify_certificates.py --bench skolem_bench.jsonl [--frontier f.jsonl]
        [--workers 12] [--ext 50000] [--out verify_result.json]
"""
import argparse
import json
import os
import sys
import time

QS = (1 << 127) - 1          # module du crible (filtre sur ; la decision est exacte)
EXT_DEFAULT = 50000
MAX_T = 12
MAX_K = 300


# ------------------------------------------------------------------ outils entiers
def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def vp(n, p):
    if n == 0:
        return 10 ** 9
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def extend_init(a, init, upto):
    """u_0..u_upto exacts (recurrence u_{n+k} = a_1 u_{n+k-1} + ... + a_k u_n)."""
    k = len(a)
    u = list(init)
    while len(u) <= upto:
        u.append(sum(a[i] * u[-1 - i] for i in range(k)))
    return u


# --- anneau (Z/m)[x]/(chi), chi = x^k - a_1 x^{k-1} - ... - a_k ; m = None -> Z
def poly_mulmod(f, g, a, m):
    k = len(a)
    r = [0] * (2 * k - 1)
    for i, fi in enumerate(f):
        if fi:
            for j, gj in enumerate(g):
                r[i + j] += fi * gj
    for d in range(2 * k - 2, k - 1, -1):
        c = r[d]
        if c:
            r[d] = 0
            for i in range(1, k + 1):
                r[d - i] += c * a[i - 1]
    r = r[:k]
    if m is not None:
        r = [x % m for x in r]
    return r


def x_pow(n, a, m):
    """coefficients r_0..r_{k-1} avec x^n = sum r_i x^i mod chi (mod m)."""
    k = len(a)
    result = [1] + [0] * (k - 1)
    base = [0, 1] + [0] * (k - 2)
    if m is not None:
        result = [x % m for x in result]
    while n:
        if n & 1:
            result = poly_mulmod(result, base, a, m)
        n >>= 1
        if n:
            base = poly_mulmod(base, base, a, m)
    return result


def u_at(n, a, u0, m):
    """u(n) (mod m, ou exact si m is None) pour n >= 0, via x^n mod chi."""
    r = x_pow(n, a, m)
    s = sum(ri * ui for ri, ui in zip(r, u0))
    return s % m if m is not None else s


def state_at(n, a, uext, m):
    """(u(n), ..., u(n+k-1)) mod m, avec uext = u_0..u_{2k-2} exacts."""
    k = len(a)
    r = x_pow(n, a, m)
    return [sum(r[i] * uext[i + j] for i in range(k)) % m for j in range(k)]


def companion_rows(a):
    k = len(a)
    M = [[0] * k for _ in range(k)]
    for i in range(k - 1):
        M[i][i + 1] = 1
    for j in range(k):
        M[k - 1][j] = a[k - 1 - j]
    return M


def matmul(A, B, m):
    n = len(A)
    return [[sum(A[i][t] * B[t][j] for t in range(n)) % m for j in range(n)] for i in range(n)]


def mat_power_via_poly(S, a, m, Mpows):
    """M^S mod m = sum_i r_i(S) M^i  (r = x^S mod chi)."""
    k = len(a)
    r = x_pow(S, a, m)
    out = [[0] * k for _ in range(k)]
    for i in range(k):
        if r[i]:
            Mi = Mpows[i]
            for p_ in range(k):
                for q_ in range(k):
                    out[p_][q_] = (out[p_][q_] + r[i] * Mi[p_][q_]) % m
    return out


# ------------------------------------------------------------------ zeros
def sieve_zeros(a, init, ext):
    """zeros candidats n in [0, ext] par crible mod QS puis test exact (x^n mod chi sur Z)."""
    k = len(a)
    coef = [a[k - 1 - i] for i in range(k)]
    s = [x % QS for x in init]
    hits = []
    for n in range(ext + 1):
        if s[0] == 0:
            if u_at(n, a, init, None) == 0:
                hits.append(n)
        nxt = 0
        for c, x in zip(coef, s):
            nxt += c * x
        s = s[1:] + [nxt % QS]
    return hits


def back_matrix(a):
    """Nt = a_k * M^{-1}, construit par sa definition ; verifie Nt * M = a_k * I."""
    k = len(a)
    Nt = [[0] * k for _ in range(k)]
    for j in range(k - 1):
        Nt[0][j] = -a[k - 2 - j]
    Nt[0][k - 1] = 1
    for i in range(1, k):
        Nt[i][i - 1] = a[k - 1]
    M = companion_rows(a)
    prod = [[sum(Nt[i][t] * M[t][j] for t in range(k)) for j in range(k)] for i in range(k)]
    assert all(prod[i][j] == (a[k - 1] if i == j else 0) for i in range(k) for j in range(k)), "Nt*M != a_k I"
    return Nt


def sieve_neg_zeros(a, init, ext):
    k = len(a)
    Nt = back_matrix(a)
    Nq = [[x % QS for x in row] for row in Nt]
    s = [x % QS for x in init]
    hits = []
    for step in range(1, ext + 1):
        s = [sum(Nq[i][j] * s[j] for j in range(k)) % QS for i in range(k)]
        if s[0] == 0:
            # test exact : X_step = Nt^step x_0 (entiers)
            X = list(init)
            for _ in range(step):
                X = [sum(Nt[i][j] * X[j] for j in range(k)) for i in range(k)]
            if X[0] == 0:
                hits.append(-step)
    hits.sort()  # forme canonique : croissant (comme les zeros naturels)
    return hits


# ------------------------------------------------------------------ p-adique
def lbound(j, p, E):
    """v_p(c_j) >= j*E - floor((j-1)/(p-1)) ; croissante en j car E >= 1."""
    return j * E - (j - 1) // (p - 1)


def j_trunc(p, E, K):
    j = 1
    while lbound(j, p, E) < K:
        j += 1
    return j - 1


def v_factorial(j, p):
    c = 0
    while j:
        j //= p
        c += j
    return c


def lam_dprime(Ms, p, E, K):
    """Lambda'' = (log M^S) / p^E mod p^K ; M^S = Ms mod p^(K+E) avec M^S = I mod p^E."""
    k = len(Ms)
    pE = p ** E
    pK = p ** K
    B = [[0] * k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            x = Ms[i][j] - (1 if i == j else 0)
            if x % pE != 0:
                raise ValueError("M^S != I mod p^E")
            B[i][j] = (x // pE) % pK
    res = [[0] * k for _ in range(k)]
    Bi = [row[:] for row in B]
    for i in range(1, K + 13):
        av = vp(i, p)
        sh = E * (i - 1) - av
        if sh < K:
            ip = i // (p ** av)
            f = (pow(p, sh) * pow(ip, -1, pK)) % pK
            if i % 2 == 0:
                f = (-f) % pK
            for r in range(k):
                for c in range(k):
                    res[r][c] = (res[r][c] + f * Bi[r][c]) % pK
        Bi = matmul(Bi, B, pK)
    return res


def disc_coefficients(a, uext, p, e, L, n0, S, K):
    """(c_0..c_J mod p^K, J, E) pour u(n0 + S y) = sum c_j y^j."""
    q = S // L
    t = 0
    while q > 1:
        if q % p:
            raise ValueError("S/L pas une puissance de p")
        q //= p
        t += 1
    if L * p ** t != S:
        raise ValueError("S != L p^t")
    E = e + t
    k = len(a)
    Q = p ** (K + E)
    Ms = mat_power_via_poly(S, a, Q, Mpows_mod(a, Q))
    Lam = lam_dprime(Ms, p, E, K)
    pK = p ** K
    J = j_trunc(p, E, K)
    y = state_at(n0, a, uext, pK)
    cs = [y[0] % pK]
    for j in range(1, J + 1):
        y = [sum(Lam[i][c] * y[c] for c in range(k)) % pK for i in range(k)]
        vj = v_factorial(j, p)
        sh = E * j - vj
        if sh >= K:
            cs.append(0)
        else:
            fj = 1
            for z in range(2, j + 1):
                fj *= z
            fj //= p ** vj
            cs.append((pow(p, sh) * y[0] * pow(fj, -1, pK)) % pK)
    return cs, J, E


_MP_CACHE = {}


def Mpows_mod(a, m):
    key = (tuple(a), m)
    if key not in _MP_CACHE:
        if len(_MP_CACHE) > 64:
            _MP_CACHE.clear()
        k = len(a)
        M = [[x % m for x in row] for row in companion_rows(a)]
        pw = [[[int(i == j) for j in range(k)] for i in range(k)]]
        for _ in range(1, k):
            pw.append(matmul(pw[-1], M, m))
        _MP_CACHE[key] = pw
    return _MP_CACHE[key]


def strassmann_degree(cs, p, K):
    vals = [vp(c, p) if c else K for c in cs]
    w = min(vals)
    if w >= K:
        raise ValueError("precision K insuffisante (tous les c_j = 0 mod p^K)")
    return max(j for j, v in enumerate(vals) if v == w)


def check_series_matches(a, init, p, n0, S, K, cs):
    """garde-fou : le polynome tronque egale u(n0 + S y) mod p^K pour y = 0..J+5."""
    pK = p ** K
    J = len(cs) - 1
    for y in range(J + 6):
        poly = 0
        for c in reversed(cs):
            poly = (poly * y + c) % pK
        if poly != u_at(n0 + S * y, a, init, pK):
            return False
    return True


# ------------------------------------------------------------------ verification d'un certificat
class Reject(Exception):
    pass


def verify_record(rec, ext, padic_only=False):
    """leve Reject si le certificat est faux. Retourne un dict de mesures."""
    a, init, k = rec["a"], rec["init"], rec["k"]
    if len(a) != k or len(init) != k or k not in (3, 4, 5):
        raise Reject("format : ordre")
    if a[-1] == 0:
        raise Reject("a_k = 0")
    zeros, negz = rec["zeros"], rec["neg_zeros"]
    n_search, neg_search = rec["n_search"], rec["neg_search"]
    cert = rec["cert"]
    p, L, e, leaves = cert["p"], cert["L"], cert["e"], cert["leaves"]
    tmax = cert.get("tmax", MAX_T)
    # ---- (a) zeros
    if zeros != sorted(set(zeros)) or negz != sorted(set(negz)):
        raise Reject("listes de zeros non triees/uniques")
    if any(z < 0 or z > n_search for z in zeros) or any(z >= 0 or z < -neg_search for z in negz):
        raise Reject("zero hors plage annoncee")
    if n_search > ext or neg_search > ext:
        raise Reject("plage annoncee > plage de verification")
    if padic_only:
        # mode test : on saute la completude par crible, mais chaque zero annonce doit etre reel
        for z in zeros:
            if u_at(z, a, init, None) != 0:
                raise Reject("zero annonce faux n=%d" % z)
        Nt_ = back_matrix(a)
        for z in negz:
            X = list(init)
            for _ in range(-z):
                X = [sum(Nt_[i][j] * X[j] for j in range(k)) for i in range(k)]
            if X[0] != 0:
                raise Reject("zero negatif annonce faux n=%d" % z)
    else:
        hits = sieve_zeros(a, init, ext)
        if [h for h in hits if h <= n_search] != zeros:
            raise Reject("zeros naturels annonces != zeros reels sur [0,%d]" % n_search)
        if any(h > n_search for h in hits):
            raise Reject("ZERO NATUREL AU-DELA DE LA PLAGE (>%d) : certificat FAUX" % n_search)
        nh = sieve_neg_zeros(a, init, ext)
        if [h for h in nh if h >= -neg_search] != negz:
            raise Reject("zeros negatifs annonces != zeros reels")
        if any(h < -neg_search for h in nh):
            raise Reject("ZERO NEGATIF AU-DELA DE LA PLAGE : certificat FAUX")
    allz = zeros + negz
    # ---- (b) convergence
    if not (isinstance(p, int) and is_prime(p)):
        raise Reject("p non premier")
    if a[-1] % p == 0:
        raise Reject("p divise a_k")
    if e != (2 if p == 2 else 1):
        raise Reject("e incorrect")
    if not (isinstance(L, int) and 1 <= L <= 10 ** 6):
        raise Reject("L hors bornes")
    pe = p ** e
    Mp = Mpows_mod(a, pe)
    ML = mat_power_via_poly(L, a, pe, Mp)
    if any((ML[i][j] - (i == j)) % pe for i in range(k) for j in range(k)):
        raise Reject("M^L != I mod p^e")
    # ---- (c) pavage
    uext = extend_init(a, init, 2 * k - 2)
    leafmap = {}
    for lf in leaves:
        n0, S, N, K = lf
        if (n0, S) in leafmap:
            raise Reject("feuille dupliquee")
        if not (isinstance(K, int) and 1 <= K <= MAX_K):
            raise Reject("K hors bornes")
        leafmap[(n0, S)] = (N, K)
    ur = []
    st_ = [x % pe for x in init]
    for _r in range(L):
        ur.append(st_[0])
        st_ = st_[1:] + [sum(a[k - 1 - i] * st_[i] for i in range(k)) % pe]
    used = set()
    stats = {"max_depth": 0, "leaves": len(leaves), "max_N": 0}

    def count_z(n0, S):
        return sum(1 for z in allz if (z - n0) % S == 0)

    def tile(n0, t):
        S = L * p ** t
        E = e + t
        stats["max_depth"] = max(stats["max_depth"], t)
        if (n0, S) in leafmap:
            N, K = leafmap[(n0, S)]
            used.add((n0, S))
            if not (0 <= n0 < S):
                raise Reject("n0 hors [0,S)")
            cs, J, E2 = disc_coefficients(a, uext, p, e, L, n0, S, K)
            try:
                Nv = strassmann_degree(cs, p, K)
            except ValueError as ex:
                raise Reject(str(ex))
            if not check_series_matches(a, init, p, n0, S, K, cs):
                raise Reject("serie tronquee != suite (garde-fou) n0=%d S=%d" % (n0, S))
            z = count_z(n0, S)
            if Nv != z or Nv != N:
                raise Reject("degre Strassmann %d, annonce %d, zeros entiers verifies %d (n0=%d S=%d)"
                             % (Nv, N, z, n0, S))
            stats["max_N"] = max(stats["max_N"], Nv)
            return
        # disque vide d'office : u(n0) != 0 mod p^E  (alors c_0 domine strictement : N = 0)
        if (ur[n0] if t == 0 else u_at(n0, a, init, p ** E)) != 0:
            if count_z(n0, S) != 0:
                raise Reject("zero entier dans un disque declare vide")
            return
        if t >= tmax or t >= MAX_T:
            raise Reject("disque non couvert (profondeur) n0=%d S=%d" % (n0, S))
        for i in range(p):
            tile(n0 + i * S, t + 1)

    for r in range(L):
        tile(r, 0)
    if used != set(leafmap):
        raise Reject("feuille orpheline (hors pavage)")
    return {"p": p, "L": L, "n_zeros": len(zeros), "n_neg_zeros": len(negz), **stats}


def _work(args):
    line, ext = args
    rec = json.loads(line)
    t0 = time.monotonic()
    try:
        m = verify_record(rec, ext)
        return rec["id"], rec["k"], True, "", m, time.monotonic() - t0
    except Reject as ex:
        return rec["id"], rec["k"], False, str(ex), None, time.monotonic() - t0
    except Exception as ex:   # toute exception = rejet
        return rec["id"], rec["k"], False, "EXC %s: %r" % (type(ex).__name__, ex), None, time.monotonic() - t0


def check_frontier_zero_lists(line, ext):
    rec = json.loads(line)
    a, init = rec["a"], rec["init"]
    hits = sieve_zeros(a, init, 2000)
    nh = sieve_neg_zeros(a, init, 2000)
    ok = hits == rec["zeros"] and nh == rec["neg_zeros"]
    return rec["id"], ok


def _work_frontier(line):
    return check_frontier_zero_lists(line, 2000)


# ------------------------------------------------------------------ selftest : mutations
def selftest(bench_path, ext):
    """certificats mutes : TOUS doivent etre rejetes ; Berstel non mute doit passer."""
    recs = [json.loads(l) for l in open(bench_path, encoding="utf-8")]
    out = []
    bers = next((r for r in recs if r["id"] == "berstel"), None)
    if bers is None:
        return [("berstel_present", False, "Berstel absent du banc certifie")]
    ok0 = True
    try:
        verify_record(bers, ext)
        if bers["zeros"] != [0, 1, 4, 6, 13, 52]:
            ok0 = False
    except Exception:
        ok0 = False
    out.append(("berstel_certifie_6_zeros", ok0, "zeros=%s" % bers["zeros"]))

    def mutated(base, fn):
        r = json.loads(json.dumps(base))
        fn(r)
        return r

    def expect_reject(name, r):
        try:
            verify_record(r, ext)
            out.append((name, False, "ACCEPTE a tort"))
        except Reject as ex:
            out.append((name, True, "rejete : %s" % ex))
        except Exception as ex:
            out.append((name, True, "rejete (exception) : %r" % ex))

    cb = bers["cert"]
    expect_reject("berstel_sans_zero_52", mutated(bers, lambda r: r["zeros"].remove(52)))
    expect_reject("berstel_zero_faux_5", mutated(bers, lambda r: r["zeros"].append(5)))
    expect_reject("berstel_degre_plus1", mutated(bers, lambda r: r["cert"]["leaves"][0].__setitem__(2, r["cert"]["leaves"][0][2] + 1)))
    expect_reject("berstel_degre_moins1", mutated(bers, lambda r: r["cert"]["leaves"][0].__setitem__(2, r["cert"]["leaves"][0][2] - 1)))
    expect_reject("berstel_L_plus1", mutated(bers, lambda r: r["cert"].__setitem__("L", cb["L"] + 1)))
    expect_reject("berstel_K_trop_petit", mutated(bers, lambda r: [lf.__setitem__(3, 1) for lf in r["cert"]["leaves"]]))
    expect_reject("berstel_feuille_retiree", mutated(bers, lambda r: r["cert"]["leaves"].pop()))
    expect_reject("berstel_p_divise_ak", mutated(bers, lambda r: (r["cert"].__setitem__("p", 2), r["cert"].__setitem__("e", 2))))
    expect_reject("berstel_p_non_premier", mutated(bers, lambda r: r["cert"].__setitem__("p", 9)))
    expect_reject("berstel_plage_zero_tronquee", mutated(bers, lambda r: r.__setitem__("n_search", 40)))
    expect_reject("berstel_S_incoherent", mutated(bers, lambda r: r["cert"]["leaves"][0].__setitem__(1, cb["L"] * 2)))
    expect_reject("berstel_pas_de_feuilles", mutated(bers, lambda r: r["cert"].__setitem__("leaves", [])))
    # --- la couche p-adique seule (sans crible de completude) doit rejeter ces mutations
    def expect_reject_padic(name, r):
        try:
            verify_record(r, ext, padic_only=True)
            out.append((name, False, "ACCEPTE a tort (p-adique seul)"))
        except Exception as ex:
            out.append((name, True, "rejete par la couche p-adique : %s" % str(ex)[:90]))

    expect_reject_padic("padic_seul_berstel_sans_52", mutated(bers, lambda r: r["zeros"].remove(52)))
    expect_reject_padic("padic_seul_berstel_sans_13", mutated(bers, lambda r: r["zeros"].remove(13)))
    expect_reject_padic("padic_seul_berstel_sans_0", mutated(bers, lambda r: r["zeros"].remove(0)))
    expect_reject_padic("padic_seul_berstel_troncature_n40",
                        mutated(bers, lambda r: (r.__setitem__("zeros", [0, 1, 4, 6, 13]), r.__setitem__("n_search", 40))))
    expect_reject("berstel_troncature_n40_crible",
                  mutated(bers, lambda r: (r.__setitem__("zeros", [0, 1, 4, 6, 13]), r.__setitem__("n_search", 40))))
    # --- certificats forges sur des suites de la frontiere : doivent tous etre rejetes
    try:
        fr = [json.loads(l) for l in open(os.path.join(os.path.dirname(os.path.abspath(bench_path)), "uncertified_frontier.jsonl"), encoding="utf-8")][:12]
    except OSError:
        fr = []
    forged_ok = 0
    forged_n = 0
    for f_ in fr:
        a_ = f_["a"]
        # plus petit premier admissible, L = ordre calcule ici par recherche brute
        for p_ in (2, 3, 5, 7, 11, 13):
            if a_[-1] % p_ == 0:
                continue
            e_ = 2 if p_ == 2 else 1
            Mp_ = Mpows_mod(a_, p_ ** e_)
            L_ = None
            for cand in range(1, 3000):
                MLc = mat_power_via_poly(cand, a_, p_ ** e_, Mp_)
                if all((MLc[i][j] - (i == j)) % (p_ ** e_) == 0 for i in range(len(a_)) for j in range(len(a_))):
                    L_ = cand
                    break
            if L_ is None:
                continue
            forged = {"id": f_["id"], "k": f_["k"], "a": a_, "init": f_["init"], "status": "certified",
                      "zeros": f_["zeros"], "neg_zeros": f_["neg_zeros"], "n_search": 2000, "neg_search": 2000,
                      "cert": {"p": p_, "L": L_, "e": e_, "leaves": [], "tmax": 8}}
            forged_n += 1
            try:
                verify_record(forged, ext, padic_only=True)
            except Exception:
                forged_ok += 1
            break
    out.append(("forges_frontiere_tous_rejetes", forged_ok == forged_n, "%d/%d rejetes" % (forged_ok, forged_n)))
    # mutation sur une suite avec zeros non triviaux (autres que Berstel)
    withz = [r for r in recs if r["id"] != "berstel" and len(r["zeros"]) + len(r["neg_zeros"]) >= 1][:3]
    for r0 in withz:
        if r0["zeros"]:
            expect_reject("%s_zero_retire" % r0["id"], mutated(r0, lambda r: r["zeros"].pop()))
        expect_reject("%s_L_plus1" % r0["id"], mutated(r0, lambda r: r["cert"].__setitem__("L", r0["cert"]["L"] + 1)))
    # suite sans zero annonce mais fausse : on lui injecte un zero faux
    nz = [r for r in recs if not r["zeros"] and not r["neg_zeros"]][:2]
    for r0 in nz:
        expect_reject("%s_zero_invente" % r0["id"], mutated(r0, lambda r: r["zeros"].append(7)))
    # --- zeros NEGATIFS : retires, inventes, mal ordonnes (chemin du crible arriere et de la recurrence arriere)
    negs = [r for r in recs if len(r["neg_zeros"]) >= 2 and r["cert"]["leaves"]]
    negs.sort(key=lambda r: (-len(r["neg_zeros"]), r["id"]))
    for r0 in negs[:2]:
        nid = r0["id"]
        # le crible arriere ne doit pas accepter un banc ou le dernier zero negatif manque ; la couche p-adique non plus
        expect_reject("%s_zero_negatif_retire" % nid, mutated(r0, lambda r: r["neg_zeros"].pop(0)))
        expect_reject_padic("%s_padic_zero_negatif_retire" % nid, mutated(r0, lambda r: r["neg_zeros"].pop(0)))
        fake = next(z for z in range(-1, -50, -1) if z not in r0["neg_zeros"])
        expect_reject("%s_zero_negatif_invente" % nid,
                      mutated(r0, lambda r: r["neg_zeros"].append(fake) or r["neg_zeros"].sort()))
        expect_reject_padic("%s_padic_zero_negatif_invente" % nid,
                            mutated(r0, lambda r: r["neg_zeros"].append(fake) or r["neg_zeros"].sort()))
        expect_reject("%s_zeros_negatifs_decroissants" % nid, mutated(r0, lambda r: r["neg_zeros"].reverse()))
    if not negs:
        out.append(("zeros_negatifs_corpus_present", False, "aucune suite avec >= 2 zeros negatifs dans le banc"))
    return out


# ------------------------------------------------------------------ pilotage
def main():
    ap = argparse.ArgumentParser()
    here = os.path.dirname(os.path.abspath(__file__))
    ap.add_argument("--bench", default=os.path.join(here, "skolem_bench.jsonl"))
    ap.add_argument("--frontier", default=os.path.join(here, "uncertified_frontier.jsonl"))
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--ext", type=int, default=EXT_DEFAULT)
    ap.add_argument("--out", default=os.path.join(here, "verify_result.json"))
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--no-selftest", action="store_true")
    args = ap.parse_args()
    from multiprocessing import Pool
    t0 = time.monotonic()
    lines = [l for l in open(args.bench, encoding="utf-8") if l.strip()]
    if args.limit:
        lines = lines[:args.limit]
    ok = 0
    fails = []
    by_order = {3: [0, 0], 4: [0, 0], 5: [0, 0]}
    cpu = 0.0
    with Pool(min(args.workers, 12)) as pool:
        for i, (rid, k, good, why, meas, dt) in enumerate(pool.imap(_work, [(l, args.ext) for l in lines], chunksize=4)):
            cpu += dt
            by_order[k][0] += 1
            if good:
                ok += 1
                by_order[k][1] += 1
            else:
                fails.append({"id": rid, "why": why})
            if (i + 1) % 500 == 0:
                print("  verifie %d/%d  (%.0fs)  faux=%d" % (i + 1, len(lines), time.monotonic() - t0, len(fails)), flush=True)
        # frontiere : coherence des listes de zeros annoncees
        fr_total = fr_ok = 0
        if os.path.exists(args.frontier) and not args.limit:
            flines = [l for l in open(args.frontier, encoding="utf-8") if l.strip()]
            for rid, good in pool.imap(_work_frontier, flines, chunksize=8):
                fr_total += 1
                fr_ok += int(good)
    t_cert = time.monotonic() - t0
    st = [] if args.no_selftest else selftest(args.bench, args.ext)
    st_pass = all(x[1] for x in st)
    res = {"n_verified": len(lines), "n_ok": ok, "n_false_certificates": len(fails),
           "by_order": {str(k): {"checked": v[0], "ok": v[1]} for k, v in by_order.items()},
           "failures": fails[:50],
           "frontier_zero_lists_checked": fr_total, "frontier_zero_lists_ok": fr_ok,
           "selftest": [{"name": n, "pass": g, "detail": d} for n, g, d in st],
           "selftest_all_pass": st_pass,
           "ext": args.ext, "time_wall_s": round(t_cert, 1), "time_cpu_sum_s": round(cpu, 1),
           "workers": min(args.workers, 12)}
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ("selftest", "failures")}, indent=1))
    for n, g, d in st:
        print(("OK  " if g else "KO  ") + n + " : " + d[:110])
    if fails:
        print("FAUX CERTIFICATS :", fails[:10])
    sys.exit(0 if (not fails and st_pass and fr_ok == fr_total) else 1)


if __name__ == "__main__":
    main()
