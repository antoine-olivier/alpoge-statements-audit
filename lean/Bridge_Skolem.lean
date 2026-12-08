import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace SkolemProblem

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Arithmetic.Roth.Subspace

def recStep (N : ℕ) (c : Fin N → ℤ) (s : Fin N → ℤ) : Fin N → ℤ :=
  fun j => if h : j.val + 1 < N then s ⟨j.val + 1, h⟩ else ∑ i : Fin N, c i * s (Fin.rev i)

def recSeq (N : ℕ) (c u0 : Fin N → ℤ) (k : ℕ) : ℤ :=
  if h : 0 < N then (recStep N c)^[k] u0 ⟨0, h⟩ else 0

def SkolemBound (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    (∃ k, recSeq N c u0 k = 0) → ∃ k ≤ B N M, recSeq N c u0 k = 0

def recSeqList (c u0 : List ℤ) (k : ℕ) : ℤ :=
  recSeq c.length (fun i => c.get i) (fun i => u0.getD i 0) k

def SkolemDecidable : Prop := ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0

def SkolemZeroSet : Prop :=
  ∃ Z : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable Z ∧ ∀ (p : List ℤ × List ℤ) (k : ℕ),
    recSeqList p.1 p.2 k = 0 ↔ k ∈ (Z p).1 ∨ ∃ progression ∈ (Z p).2, progression.1 ≤ k ∧ k % progression.2 = progression.1 % progression.2

end Arithmetic.Roth.Subspace

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def IsLinearRecurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def recurrenceCharPoly {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def IsSimpleRecurrence (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence a u ∧ (recurrenceCharPoly a).Separable ∧ (recurrenceCharPoly a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def torsionBound (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField Polynomial

def ZerosPeriodicFrom (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def skolemPeriod (N : ℕ) : ℕ := (torsionBound N.factorial).factorial

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField Polynomial

def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

end Arithmetic.Roth.Subspace

end

namespace Arithmetic.Roth.Subspace

def skolemExplicit (N M : ℕ) : ℕ :=
  let F := N.factorial
  let P := ((2 * F) ^ (F + 1)).factorial
  let R := N ^ 2 * (M + 1) ^ P * (2 * P) ^ N * (F * (N ^ N * (M + 1) ^ N) ^ N)
  let T := (N + 1) * ((F + 1) * 2 ^ 2 ^ AbcStatement.tower 4 (N + N + F + 440)) *
      (1 + P * (M + 1) + N * R + (N + 1) * ((F + 1) * (2 * F ^ 3)) * (M + 2)) + R + 1
  (N + 1) * (P * (T + 1)) + N + P

def skolemBound_explicit : Prop := SkolemBound skolemExplicit

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def computable_skolemExplicit : Prop := Computable₂ skolemExplicit

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

def skolemZerosPeriodic_explicit : Prop := SkolemZerosPeriodic skolemPeriod skolemExplicit

end Arithmetic.Roth.Subspace

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def PositivityThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ᶠ m in Filter.atTop, 0 ≤ u m) → ∀ m, N k H ≤ m → 0 ≤ u m

def PositivityFiniteWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsSimpleRecurrence k H a u →
    (∀ m ≤ N k H, 0 ≤ u m) → ∀ m, 0 ≤ u m

end Arithmetic.Roth.Subspace

end

noncomputable section

namespace Arithmetic.Roth.Subspace

open NumberField

def recurrenceStep (a w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) a w).sum]

def listRecurrence (a init : List ℤ) (m : ℕ) : ℤ := ((recurrenceStep a)^[m] init).headD 0

def IsSimpleList (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly fun i : Fin a.length => a.get i).Separable ∧
    (recurrenceCharPoly fun i : Fin a.length => a.get i).coeff 0 ≠ 0

end Arithmetic.Roth.Subspace

end

namespace Arithmetic.Roth.Subspace

def positivityDecision : Prop :=
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsSimpleList a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence a init m)

end Arithmetic.Roth.Subspace

namespace Arithmetic.Roth.Subspace

open AbcStatement (tower)

def signsExplicit (k H : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[7] (k.factorial + H + 490)

def positivity_explicit : Prop := PositivityThresholdWith signsExplicit ∧ PositivityFiniteWith signsExplicit

end Arithmetic.Roth.Subspace

def Statement : Prop :=
  Arithmetic.Roth.Subspace.SkolemDecidable ∧
  Arithmetic.Roth.Subspace.SkolemZeroSet ∧
  Arithmetic.Roth.Subspace.skolemBound_explicit ∧
  Arithmetic.Roth.Subspace.computable_skolemExplicit ∧
  Arithmetic.Roth.Subspace.positivityDecision ∧
  Arithmetic.Roth.Subspace.skolemZerosPeriodic_explicit ∧
  Arithmetic.Roth.Subspace.positivity_explicit

theorem statement : Statement := sorry

end SkolemProblem

/-!
# Clean-room twin: the Skolem problem and its computable decidability

Written blind under protocol USR-05, from the classical literature only:
* Skolem (1934), Mahler (1935), Lech (1953): the zero set of a linear recurrence is a
  finite set plus finitely many arithmetic progressions. Ineffective.
* Skolem problem: given an integer linear recurrence, decide whether it has a zero. Open.
* Order `≤ 4`: decidable (Mignotte–Shorey–Tijdeman 1984; Vereshchagin 1985). Theorem.

The decidability trap (USR-01). In classical Lean every predicate has a `Decidable`
instance via `Classical.dec` (see `classical_decidable_is_free`), so `DecidablePred` says
nothing. We use `ComputablePred` (Mathlib `Computability.Halting`): the Boolean function
`fun r => decide (HasZero r)` must be partial recursive on the `Primcodable` type
`List ℤ × List ℤ`. Equivalently, a total `Computable` decider `Recurrence → Bool`.

Encoding. `r = (cs, init)` with `cs = [a₀, …, a_{k-1}]`, `init = [u 0, …, u (k-1)]`,
`u (n + k) = a₀ u n + a₁ u (n+1) + … + a_{k-1} u (n+k-1)`.
The state is the window `[u n, …, u (n+k-1)]`; `u n` is its head.
Mismatched lengths are still linear recurrences (`List.zipWith` truncates), so the
predicate is meaningful on every input; `WellFormed` is a computable side condition.
The empty recurrence gives `u n = 0` (`List.headD [] 0`), i.e. the zero sequence.
-/

set_option autoImplicit false

namespace CleanRoom.Skolem

/-- Integer linear recurrence: (coefficients, initial values). -/
abbrev Recurrence := List ℤ × List ℤ

/-- Coefficients and initial values have the same length (the order). -/
def WellFormed (r : Recurrence) : Prop := r.1.length = r.2.length

/-- Order of the recurrence. -/
def order (r : Recurrence) : ℕ := r.1.length

/-- One step of the window `[u n, …, u (n+k-1)] ↦ [u (n+1), …, u (n+k)]`. -/
def step (cs w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) cs w).sum]

/-- The `n`-th term `u n`. -/
def term (r : Recurrence) (n : ℕ) : ℤ := ((step r.1)^[n] r.2).headD 0

/-- The Skolem predicate: the sequence has a zero. -/
def HasZero (r : Recurrence) : Prop := ∃ n : ℕ, term r n = 0

/-- The trap, proved: a `DecidablePred` instance exists for free in classical Lean. -/
theorem classical_decidable_is_free : Nonempty (DecidablePred HasZero) :=
  ⟨Classical.decPred _⟩

/-- **Skolem problem, decidable (OPEN):** the predicate is computable. -/
def SkolemComputable : Prop := ComputablePred HasZero

/-- Same, as an explicit total computable decider, correct on well-formed inputs. -/
def SkolemDecider : Prop :=
  ∃ f : Recurrence → Bool, Computable f ∧
    ∀ r : Recurrence, WellFormed r → (f r = true ↔ HasZero r)

/-- Decider restricted to orders `≤ k`. For `k = 4` this is a THEOREM
(Mignotte–Shorey–Tijdeman 1984, Vereshchagin 1985); for `k ≥ 5` it is open. -/
def SkolemDeciderOrderLE (k : ℕ) : Prop :=
  ∃ f : Recurrence → Bool, Computable f ∧
    ∀ r : Recurrence, WellFormed r → order r ≤ k → (f r = true ↔ HasZero r)

/-- The order-`≤ 4` theorem, as a named statement. -/
def SkolemOrderLE4 : Prop := SkolemDeciderOrderLE 4

/-- Sanity: a full decider gives every bounded-order decider. -/
theorem SkolemDecider.orderLE {k : ℕ} (h : SkolemDecider) : SkolemDeciderOrderLE k := by
  obtain ⟨f, hf, hc⟩ := h
  exact ⟨f, hf, fun r hr _ => hc r hr⟩

/-! ## Non-vacuity -/

/-- Fibonacci: `u 10 = 55`. -/
example : term ([1, 1], [0, 1]) 10 = 55 := by decide

/-- Fibonacci has a zero at `n = 0`. -/
example : HasZero ([1, 1], [0, 1]) := ⟨0, by decide⟩

/-- `u (n+1) = 2 u n`, `u 0 = 1`: closed form `u n = 2 ^ n`. -/
theorem iterate_double (n : ℕ) : (step [2])^[n] [1] = [2 ^ n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [step, pow_succ, mul_comm]

/-- The doubling sequence never vanishes: `HasZero` is not trivially true. -/
example : ¬ HasZero ([2], [1]) := by
  rintro ⟨n, hn⟩
  simp [term, iterate_double] at hn

end CleanRoom.Skolem

/-! # USR-05 bridge: Theirs (`SkolemProblem.SkolemDecidable`) ↔ Ours (`CleanRoom.Skolem.SkolemComputable`)

Both are `ComputablePred` on `List ℤ × List ℤ`, with different encodings:
* coefficient order: theirs `∑ i, c i * s (Fin.rev i)` (newest term first), ours `zipWith cs w`
  (oldest term first);
* lengths: theirs order = `c.length`, initial values padded/truncated with `getD _ 0`; ours
  order = initial-window length, `zipWith` truncates the coefficients.
Two primitive-recursive re-encodings (`toOurs`, `toTheirs`) are many-one reductions both
ways, so the two predicates are computable together. -/

namespace Bridge.Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

theorem sum_zipWith_eq (cs w : List ℤ) :
    (List.zipWith (· * ·) cs w).sum =
      ∑ i ∈ Finset.range w.length, cs.getD i 0 * w.getD i 0 := by
  induction w generalizing cs with
  | nil => simp
  | cons a w ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons]
      rw [Finset.sum_range_succ', ih cs]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem step_ofFn {N : ℕ} (hN : 0 < N) (cs : List ℤ) (s : Fin N → ℤ) :
    CleanRoom.Skolem.step cs (List.ofFn s) =
      List.ofFn (recStep N (fun i => cs.getD (Fin.rev i : ℕ) 0) s) := by
  apply List.ext_getElem
  · simp [CleanRoom.Skolem.step]; omega
  · intro j h1 h2
    simp only [List.length_ofFn] at h2
    rw [List.getElem_ofFn]
    unfold recStep
    simp only [CleanRoom.Skolem.step, List.getElem_append, List.length_tail, List.length_ofFn]
    by_cases hj : j + 1 < N
    · rw [dif_pos hj, dif_pos (by omega : j < N - 1)]
      simp
    · rw [dif_neg hj, dif_neg (by omega : ¬ j < N - 1), List.getElem_singleton]
      rw [sum_zipWith_eq, List.length_ofFn, Finset.sum_range]
      exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by
        simp [List.getD_eq_getElem?_getD, Fin.revPerm_apply])

theorem iterate_step_ofFn {N : ℕ} (hN : 0 < N) (cs : List ℤ) (s : Fin N → ℤ) (k : ℕ) :
    (CleanRoom.Skolem.step cs)^[k] (List.ofFn s) =
      List.ofFn ((recStep N (fun i => cs.getD (Fin.rev i : ℕ) 0))^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_ofFn hN]

theorem term_ofFn {N : ℕ} (hN : 0 < N) (cs : List ℤ) (s : Fin N → ℤ) (k : ℕ) :
    CleanRoom.Skolem.term (cs, List.ofFn s) k =
      recSeq N (fun i => cs.getD (Fin.rev i : ℕ) 0) s k := by
  unfold CleanRoom.Skolem.term recSeq
  rw [dif_pos hN, iterate_step_ofFn hN]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [List.ofFn_succ, List.headD_cons]
  rfl

theorem recSeqList_eq (c u : List ℤ) (N : ℕ) (hc : c.length = N) (f g : Fin N → ℤ)
    (hf : ∀ i : Fin N, c.getD i 0 = f i) (hg : ∀ i : Fin N, u.getD i 0 = g i) (k : ℕ) :
    recSeqList c u k = recSeq N f g k := by
  subst hc
  unfold recSeqList
  have e1 : (fun i : Fin c.length => c.get i) = f := by
    funext i; rw [← hf i, List.getD_eq_getElem (hn := i.isLt)]; rfl
  have e2 : (fun i : Fin c.length => u.getD i 0) = g := by
    funext i; exact hg i
  rw [e1, e2]

theorem map_range_eq_ofFn (N : ℕ) (f : ℕ → ℤ) :
    (List.range N).map f = List.ofFn (fun i : Fin N => f i) := by
  apply List.ext_getElem <;> simp

/-! ## Theirs ≤₀ Ours -/

def toOurs (p : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (p.1.reverse, (List.range p.1.length).map fun i => p.2.getD i 0)

theorem toOurs_computable : Computable toOurs :=
  Primrec.to_comp <| Primrec.pair (Primrec.list_reverse.comp Primrec.fst)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (Primrec₂.comp (f := fun (l : List ℤ) (n : ℕ) => l.getD n 0) (Primrec.list_getD 0)
        (Primrec.snd.comp Primrec.fst) Primrec.snd))

theorem theirs_le_ours :
    (fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0) ≤₀ CleanRoom.Skolem.HasZero := by
  refine ⟨toOurs, toOurs_computable, ?_⟩
  rintro ⟨c, u⟩
  rcases Nat.eq_zero_or_pos c.length with h0 | hN
  · have hc : c = [] := List.length_eq_zero_iff.mp h0
    subst hc
    constructor <;> intro _
    · exact ⟨0, by simp [toOurs, CleanRoom.Skolem.term]⟩
    · exact ⟨0, by simp [recSeqList, recSeq]⟩
  · have key : ∀ k, CleanRoom.Skolem.term (toOurs (c, u)) k = recSeqList c u k := by
      intro k
      simp only [toOurs]
      rw [map_range_eq_ofFn, term_ofFn hN]
      symm
      apply recSeqList_eq c u c.length rfl
      · intro i
        have h1 : ((Fin.rev i : Fin c.length) : ℕ) < c.reverse.length := by
          simp [Fin.val_rev]; omega
        rw [List.getD_eq_getElem (hn := i.isLt), List.getD_eq_getElem (hn := h1), List.getElem_reverse]
        congr 1
        simp [Fin.val_rev]; omega
      · intro i; rfl
    simp only [CleanRoom.Skolem.HasZero, key]

/-! ## Ours ≤₀ Theirs -/

def toTheirs (p : List ℤ × List ℤ) : List ℤ × List ℤ :=
  ((List.range p.2.length).map fun i => p.1.getD (p.2.length - 1 - i) 0, p.2)

theorem toTheirs_computable : Computable toTheirs :=
  Primrec.to_comp <| Primrec.pair
    (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec₂.comp (f := fun (l : List ℤ) (n : ℕ) => l.getD n 0) (Primrec.list_getD 0)
        (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_sub.comp
          (Primrec.nat_sub.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.const 1)) Primrec.snd)))
    Primrec.snd

theorem ours_le_theirs :
    CleanRoom.Skolem.HasZero ≤₀ (fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0) := by
  refine ⟨toTheirs, toTheirs_computable, ?_⟩
  rintro ⟨cs, w⟩
  rcases Nat.eq_zero_or_pos w.length with h0 | hm
  · have hw : w = [] := List.length_eq_zero_iff.mp h0
    subst hw
    constructor <;> intro _
    · exact ⟨0, by simp [toTheirs, recSeqList, recSeq]⟩
    · exact ⟨0, by simp [CleanRoom.Skolem.term]⟩
  · have key : ∀ k, CleanRoom.Skolem.term (cs, w) k =
        recSeqList (toTheirs (cs, w)).1 (toTheirs (cs, w)).2 k := by
      intro k
      have h := term_ofFn hm cs w.get k
      rw [List.ofFn_get] at h
      rw [h]
      symm
      apply recSeqList_eq _ _ w.length (by simp [toTheirs])
      · intro i
        have hi : (i : ℕ) < ((List.range w.length).map
            fun j => cs.getD (w.length - 1 - j) 0).length := by simp
        simp only [toTheirs]
        rw [List.getD_eq_getElem (hn := hi)]
        have e : w.length - 1 - (i : ℕ) = ((Fin.rev i : Fin w.length) : ℕ) := by
          simp only [Fin.val_rev]; omega
        simp only [List.getElem_map, List.getElem_range]
        rw [e]
      · intro i
        simp only [toTheirs]
        rw [List.getD_eq_getElem (hn := i.isLt)]; rfl
    simp only [CleanRoom.Skolem.HasZero, key]

/-- **Bridge.** Their `SkolemDecidable` and our `SkolemComputable` are equivalent. -/
theorem theirs_iff_ours : SkolemDecidable ↔ CleanRoom.Skolem.SkolemComputable :=
  ⟨fun h => ComputablePred.computable_of_manyOneReducible ours_le_theirs h,
   fun h => ComputablePred.computable_of_manyOneReducible theirs_le_ours h⟩

end Bridge.Skolem

#print axioms Bridge.Skolem.theirs_iff_ours
