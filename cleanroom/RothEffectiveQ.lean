import Mathlib

/-!
# Clean-room twin: Roth's theorem over ℚ and its effective forms

Written blind under protocol USR-05, from the classical literature only:
* K. F. Roth (1955): for real algebraic irrational `α` and `ε > 0`,
  `|α - p/q| < q^-(2+ε)` has finitely many solutions. Ineffective.
* H. Davenport, K. F. Roth (1955); E. Bombieri, A. van der Poorten (1988);
  J.-H. Evertse (1997): the NUMBER of solutions is effectively bounded (theorem).
* Effective bound on the SIZE `q` of the solutions: open problem.

The effectivity trap (USR-01). In classical Lean, `∃ B, ∀ solution, q ≤ B` for a fixed
`α, ε` follows from finiteness alone (`exists_height_bound_of_finite` below), and
`∀ α ε, ∃ f, Computable f ∧ …` is met by a constant function. Effectivity is only
captured when ONE computable function `B` is quantified OUTSIDE and takes a finite
description of `α` and of `ε` as input. We do this with `Computable₂` on a
`Primcodable` description type built from `List ℤ` and `ℤ × ℕ`.

Conventions: `x ^ (y : ℝ)` with `x = q ≥ 1` is the usual power; `q = 0` is excluded by
`0 < q`, so `/ 0` junk never appears.
-/

set_option autoImplicit false

namespace CleanRoom.Roth

/-- Solutions `(p, q)`, `q > 0`, of the Roth inequality `|α - p/q| < 1 / q^(2+ε)`. -/
def RothSolutions (α ε : ℝ) : Set (ℤ × ℕ) :=
  {pq | 0 < pq.2 ∧ |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < 1 / (pq.2 : ℝ) ^ (2 + ε)}

/-- Roth's theorem (1955), finiteness form. Classical, ineffective. -/
def RothTheorem : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε : ℝ, 0 < ε →
    (RothSolutions α ε).Finite

/-- Roth's theorem, constant form: `|α - p/q| ≥ c(α, ε) / q^(2+ε)`. Ineffective. -/
def RothTheoremConst : Prop :=
  ∀ α : ℝ, IsAlgebraic ℚ α → Irrational α → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℤ, ∀ q : ℕ, 0 < q →
      c / (q : ℝ) ^ (2 + ε) ≤ |α - (p : ℝ) / (q : ℝ)|

/-- The trap, proved: a per-instance height bound is a classical consequence of finiteness,
so a statement of that shape says nothing more than Roth. -/
theorem exists_height_bound_of_finite {α ε : ℝ} (h : (RothSolutions α ε).Finite) :
    ∃ B : ℕ, ∀ pq ∈ RothSolutions α ε, pq.2 ≤ B := by
  obtain ⟨B, hB⟩ := (h.image Prod.snd).bddAbove
  exact ⟨B, fun pq hpq => hB ⟨pq, hpq, rfl⟩⟩

/-! ## Finite descriptions of real algebraic numbers -/

/-- Finite description of a real algebraic number: integer coefficients
`[c₀, c₁, …, c_d]` (constant term first) and an isolating interval `[lo, hi]` with
`lo = l / (l' + 1)`, `hi = h / (h' + 1)`. Every real algebraic number has one. -/
abbrev Desc := List ℤ × (ℤ × ℕ) × (ℤ × ℕ)

/-- Horner evaluation of `c₀ + c₁ x + … + c_d x^d`. -/
def polyEval (cs : List ℤ) (x : ℝ) : ℝ := cs.foldr (fun c acc => (c : ℝ) + x * acc) 0

/-- Left end of the isolating interval. -/
noncomputable def Desc.lo (d : Desc) : ℝ := (d.2.1.1 : ℝ) / ((d.2.1.2 : ℝ) + 1)

/-- Right end of the isolating interval. -/
noncomputable def Desc.hi (d : Desc) : ℝ := (d.2.2.1 : ℝ) / ((d.2.2.2 : ℝ) + 1)

/-- `d` describes `α`: the polynomial is nonzero, and `α` is its unique root in `[lo, hi]`. -/
def Represents (d : Desc) (α : ℝ) : Prop :=
  (∃ c ∈ d.1, c ≠ 0) ∧ polyEval d.1 α = 0 ∧ d.lo ≤ α ∧ α ≤ d.hi ∧
    ∀ β : ℝ, d.lo ≤ β → β ≤ d.hi → polyEval d.1 β = 0 → β = α

/-- Rational exponents `ε = 1 / (k + 1)`; every `ε > 0` dominates one of them, so no
generality is lost for finiteness and bounds. -/
noncomputable def epsOf (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- **Effective Roth, height form (OPEN).** One computable `B` such that every solution
of `|α - p/q| < q^-(2+1/(k+1))` has `q ≤ B(d, k)`, where `d` describes `α`. -/
def EffectiveRothHeight : Prop :=
  ∃ B : Desc → ℕ → ℕ, Computable₂ B ∧
    ∀ d : Desc, ∀ k : ℕ, ∀ α : ℝ, Represents d α → Irrational α →
      ∀ pq ∈ RothSolutions α (epsOf k), pq.2 ≤ B d k

/-- **Effective Roth, counting form (THEOREM: Davenport–Roth 1955).** One computable `M`
bounding the number of solutions. It does not locate them. -/
def EffectiveRothCount : Prop :=
  ∃ M : Desc → ℕ → ℕ, Computable₂ M ∧
    ∀ d : Desc, ∀ k : ℕ, ∀ α : ℝ, Represents d α → Irrational α →
      (RothSolutions α (epsOf k)).Finite ∧ (RothSolutions α (epsOf k)).ncard ≤ M d k

/-- Effective height implies finiteness for all described `α`: the open statement is at
least as strong as Roth (sanity check of the quantifier order). -/
theorem finite_of_effectiveRothHeight (h : EffectiveRothHeight) (d : Desc) (k : ℕ) (α : ℝ)
    (hd : Represents d α) (hα : Irrational α) :
    ∃ B : ℕ, ∀ pq ∈ RothSolutions α (epsOf k), pq.2 ≤ B := by
  obtain ⟨B, -, hB⟩ := h
  exact ⟨B d k, hB d k α hd hα⟩

/-! ## Non-vacuity -/

/-- `epsOf k > 0`. -/
theorem epsOf_pos (k : ℕ) : 0 < epsOf k := by
  unfold epsOf
  positivity

end CleanRoom.Roth
