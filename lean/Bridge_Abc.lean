import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRationals

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

end AbcStatement

end

section

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

def Statement : Prop :=
  AbcStatement.AbcInequality

theorem statement : Statement := sorry

end AbcInequalityRationals


/-!
# Clean-room twin: the abc conjecture over ℤ

Written blind under protocol USR-05 (no access to any third-party statement file),
from the classical literature only:
* D. W. Masser (1985), J. Oesterlé (1988): classical abc conjecture.
* O. Robert, C. L. Stewart, G. Tenenbaum, "A refinement of the abc conjecture",
  Bull. London Math. Soc. 46 (2014): uniform form, optimal at first order (`4√3`).
* A. Baker, "Experiments on the abc-conjecture", Publ. Math. Debrecen 65 (2004):
  fully explicit form, no existential constant.

Mathlib conventions that matter here:
* `Nat.primeFactors 0 = ∅`, hence `rad 0 = 1`. Triples below have `0 < a`, `0 < b`,
  so `a * b * c ≠ 0` and this junk value is never reached.
* `Real.log 0 = 0`; `Real.log` is negative on `(0, 1)`; `Real.sqrt` of a negative number
  is `0`; `x / 0 = 0`. In the uniform form the free constant `K` absorbs the radicals
  `R ≤ 2` where `log (log R) ≤ 0` (see the docstring there).
* `x ^ (y : ℝ)` is `Real.rpow`; all bases below are `≥ 1` or `≥ 0`, so it is the usual power.
-/

set_option autoImplicit false

namespace CleanRoom.Abc

/-- Radical of a natural number: product of its distinct prime divisors.
Convention inherited from `Nat.primeFactors`: `rad 0 = 1` and `rad 1 = 1`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- An abc triple over ℤ: `0 < a`, `0 < b`, `a + b = c`, `gcd(a, b) = 1`.
With `a + b = c`, `gcd(a, b) = 1` already gives pairwise coprimality of `a, b, c`. -/
def IsAbcTriple (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ a + b = c ∧ Int.gcd a b = 1

/-- `rad(abc)` as a natural number. -/
def radABC (a b c : ℤ) : ℕ := rad (a * b * c).natAbs

/-- `ω(abc)`: number of distinct primes dividing `abc`. -/
def omegaABC (a b c : ℤ) : ℕ := (a * b * c).natAbs.primeFactors.card

/-- Classical abc conjecture (Masser–Oesterlé), constant form:
for every `ε > 0` there is `K(ε) > 0` with `c ≤ K(ε) · rad(abc)^(1+ε)`. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℤ, IsAbcTriple a b c → (c : ℝ) ≤ K * (radABC a b c : ℝ) ^ (1 + ε)

/-- Classical abc conjecture, finiteness form: for every `ε > 0` only finitely many
abc triples have `c > rad(abc)^(1+ε)`. Classically equivalent to `AbcConjecture`. -/
def AbcConjectureFinite : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {t : ℤ × ℤ × ℤ | IsAbcTriple t.1 t.2.1 t.2.2 ∧
        (radABC t.1 t.2.1 t.2.2 : ℝ) ^ (1 + ε) < (t.2.2 : ℝ)}.Finite

/-- Uniform form, first-order term of Robert–Stewart–Tenenbaum (2014):
for every `δ > 0` there is `K(δ) > 0` with
`c ≤ K(δ) · R · exp((4√3 + δ) · √(log R / log log R))`, `R = rad(abc)`.
RST argue that the constant `4√3` cannot be lowered ("optimal at first order").
Junk values: `R = 2` (only for `1 + 1 = 2`) gives `log (log 2) < 0`, the ratio is
negative and `Real.sqrt` returns `0`; the bound becomes `K · 2`, harmless since `K` is
free. `R = 1` never occurs for an abc triple (`c ≥ 2`). -/
def AbcUniformRST : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℤ, IsAbcTriple a b c →
      (c : ℝ) ≤ K * (radABC a b c : ℝ) *
        Real.exp ((4 * Real.sqrt 3 + δ) *
          Real.sqrt (Real.log (radABC a b c : ℝ) / Real.log (Real.log (radABC a b c : ℝ))))

/-- Fully explicit form (A. Baker 2004): `c < (6/5) · N · (log N)^ω / ω!` with
`N = rad(abc)` and `ω = ω(abc)`. No existential constant: one triple refutes it. -/
def AbcExplicitBaker : Prop :=
  ∀ a b c : ℤ, IsAbcTriple a b c →
    (c : ℝ) < 6 / 5 * (radABC a b c : ℝ) *
      Real.log (radABC a b c : ℝ) ^ omegaABC a b c / ((omegaABC a b c).factorial : ℝ)

/-! ## Non-vacuity of the hypotheses -/

/-- `1 + 8 = 9` is an abc triple (quality `log 9 / log 6 > 1`). -/
example : IsAbcTriple 1 8 9 := by
  unfold IsAbcTriple
  norm_num

/-- `2 + 3 = 5` is an abc triple. -/
example : IsAbcTriple 2 3 5 := by
  unfold IsAbcTriple
  norm_num

/-- The hypothesis rules out non-coprime triples such as `2 + 2 = 4`. -/
example : ¬ IsAbcTriple 2 2 4 := by
  unfold IsAbcTriple
  norm_num

end CleanRoom.Abc

/-! # USR-05 bridge: Theirs (`AbcInequalityRationals`) → Ours (`CleanRoom.Abc`)

`AbcInequality` (theirs, explicit constant `tower 3 (12 n + 90)`, ε = 1/(n+1)) implies
`AbcConjecture` (ours, `∀ ε > 0, ∃ K > 0`). The converse is NOT provable: ours has no
explicit constant. The tower constant is `generalize`d before use: unfolding it makes
`whnf` time out (measured: heartbeat timeout at 200000). -/

namespace Bridge.Abc

open AbcInequalityRationals.AbcStatement

theorem tower_succ_pos (h x : ℕ) : 0 < tower (h + 1) x := by
  simp only [tower]; positivity

theorem naturalRadical_one_le (m : ℕ) : 1 ≤ naturalRadical m := by
  unfold naturalRadical
  exact Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

theorem radABC_eq (a b c : ℤ) :
    CleanRoom.Abc.radABC a b c = naturalRadical (a.natAbs * b.natAbs * c.natAbs) := by
  simp [CleanRoom.Abc.radABC, CleanRoom.Abc.rad, naturalRadical, Int.natAbs_mul]

theorem theirs_imp_ours : AbcInequality → CleanRoom.Abc.AbcConjecture := by
  intro h ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hpos : 0 < tower 3 (12 * n + 90) := tower_succ_pos 2 _
  have key0 : NaturalInequalityAt (1 / ((n : ℝ) + 1)) ((tower 3 (12 * n + 90) : ℕ) : ℝ) := h n
  generalize tower 3 (12 * n + 90) = T at hpos key0
  refine ⟨(T : ℝ), by exact_mod_cast hpos, ?_⟩
  rintro a b c ⟨ha, hb, habc, hg⟩
  have hc : 0 < c := by omega
  have key := key0 a.natAbs b.natAbs c.natAbs (by omega) (by omega) hg (by omega)
  have hcR : (c : ℝ) = ((c.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs]; simp [abs_of_pos hc]
  rw [hcR, radABC_eq]
  refine key.trans ?_
  have h1 : (1 : ℝ) ≤ (naturalRadical (a.natAbs * b.natAbs * c.natAbs) : ℝ) := by
    exact_mod_cast naturalRadical_one_le _
  have hK : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
  have hn' : 1 / ((n : ℝ) + 1) ≤ ε := hn.le
  gcongr

end Bridge.Abc

#print axioms Bridge.Abc.theirs_imp_ours
