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

/-! # USR-01 shortcut probe on `SkolemProblem.lean`

Finding: the classical shortcut does NOT reach the statement, and this file proves why.

S1. `∃ B, SkolemBound B` (bound quantified existentially, no computability, no explicit
    formula) is a THEOREM of classical Lean: pure finiteness + `Classical.choice`, no
    number theory. A statement of that shape would carry no content.
    The archive blocks it at `SkolemProblem.lean:103`:
    `def skolemBound_explicit : Prop := SkolemBound skolemExplicit` (closed-form bound).
S2. A `DecidablePred` instance for the Skolem predicate is free (`Classical.decPred`).
    The archive blocks it at `SkolemProblem.lean:33`: `SkolemDecidable` is `ComputablePred`,
    which demands a partial-recursive decider, not a classical instance. -/

namespace Shortcut.Skolem

open SkolemProblem.Arithmetic.Roth.Subspace

open Classical in
/-- S1: the existential bound is classically free. -/
theorem exists_skolemBound : ∃ B : ℕ → ℕ → ℕ, SkolemBound B := by
  have hfin : ∀ N M : ℕ, ∃ b : ℕ, ∀ c u0 : Fin N → ℤ, (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
      ∀ h : ∃ k, recSeq N c u0 k = 0, Nat.find h ≤ b := by
    intro N M
    let T : Set (Fin N → ℤ) := Set.pi Set.univ fun _ => Set.Icc (-(M : ℤ)) M
    have hT : T.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
    let f : (Fin N → ℤ) × (Fin N → ℤ) → ℕ := fun p =>
      if h : ∃ k, recSeq N p.1 p.2 k = 0 then Nat.find h else 0
    obtain ⟨b, hb⟩ := ((hT.prod hT).image f).bddAbove
    refine ⟨b, fun c u0 hc hu h => ?_⟩
    have hmem : (c, u0) ∈ T ×ˢ T := by
      refine ⟨fun i _ => ?_, fun i _ => ?_⟩
      · exact abs_le.mp (hc i)
      · exact abs_le.mp (hu i)
    have := hb ⟨(c, u0), hmem, rfl⟩
    simpa [f, h] using this
  choose B hB using hfin
  refine ⟨B, fun N M c u0 hc hu h => ⟨Nat.find h, hB N M c u0 hc hu h, Nat.find_spec h⟩⟩

/-- S2: a classical `DecidablePred` for the Skolem predicate is free. -/
theorem classical_decidable_free :
    Nonempty (DecidablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0) :=
  ⟨Classical.decPred _⟩

/-- Unfolding check: `SkolemDecidable` is literally `ComputablePred` (no `Decidable` leak). -/
example : SkolemDecidable = ComputablePred fun p : List ℤ × List ℤ => ∃ k, recSeqList p.1 p.2 k = 0 :=
  rfl

end Shortcut.Skolem

#print axioms Shortcut.Skolem.exists_skolemBound
#print axioms Shortcut.Skolem.classical_decidable_free
