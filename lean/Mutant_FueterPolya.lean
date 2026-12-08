import Mathlib

/-!
# Sharpness mutants for Alpoge `FueterPolyaExplicit.lean` (0 sorry)

The corpus block below is copied verbatim from
`alpoge41/extracted/statements_only/FueterPolyaExplicit.lean`, with only the line
`theorem statement : Statement := sorry` removed.

* Mutant (a): drop `Odd n` (keep the tower lower bound) → false, for every threshold `z`.
* Mutant (b): drop the tower lower bound (keep `Odd n`) → false, witness `n = 3`,
  `(-39, 5)` vs `(-36, -16)`: both give `-58944`.
-/

-- ===== corpus block (verbatim, sorry theorem removed) =====
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace FueterPolyaExplicit

namespace Arithmetic.Deduction.RationalValues

def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

end Arithmetic.Deduction.RationalValues

def Statement : Prop :=
  Arithmetic.Deduction.RationalValues.InjectiveFrom 421

end FueterPolyaExplicit
-- ===== end corpus block =====

namespace IntraBridges.MutantFueterPolya

open FueterPolyaExplicit.Arithmetic.Deduction.RationalValues

/-- Mutant (a) predicate: `InjectiveFrom` with the `Odd n` hypothesis deleted. -/
def InjectiveFromNoOdd (z : ℕ) : Prop := ∀ n : ℕ, (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

/-- Mutant (b) predicate: `InjectiveFrom` with the tower lower bound deleted. -/
def InjectiveOddNoBound : Prop := ∀ n : ℕ, Odd n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

/-- Mutant (a) is false at every threshold: take the even exponent `n = 2 * tower`,
then `(-1, 0)` and `(1, 0)` collide. -/
theorem mutant_a_false (z : ℕ) : ¬ InjectiveFromNoOdd z := by
  intro h
  set T := (fun x : ℕ => 2 ^ x)^[6] z with hT
  have hle : T ≤ 2 * T := by omega
  have hinj := h (2 * T) hle
  have hcoll : ((-1 : ℚ), (0 : ℚ)).1 ^ (2 * T) + 3 * ((-1 : ℚ), (0 : ℚ)).2 ^ (2 * T)
      = ((1 : ℚ), (0 : ℚ)).1 ^ (2 * T) + 3 * ((1 : ℚ), (0 : ℚ)).2 ^ (2 * T) := by
    simp only
    rw [Even.neg_one_pow ⟨T, by ring⟩, one_pow]
  have := hinj hcoll
  simp only [Prod.mk.injEq] at this
  norm_num at this

/-- In particular the corpus threshold `z = 421` (the one used in `Statement`). -/
theorem mutant_a_false_at_421 : ¬ InjectiveFromNoOdd 421 := mutant_a_false 421

/-- The collision behind mutant (b). -/
theorem collision_n3 :
    ((-39 : ℚ) ^ 3 + 3 * (5 : ℚ) ^ 3 = -58944) ∧ ((-36 : ℚ) ^ 3 + 3 * (-16 : ℚ) ^ 3 = -58944) := by
  constructor <;> norm_num

/-- Mutant (b) is false: at `n = 3` the map is not injective. -/
theorem mutant_b_false : ¬ InjectiveOddNoBound := by
  intro h
  have hinj := h 3 ⟨1, by norm_num⟩
  have hcoll : ((-39 : ℚ), (5 : ℚ)).1 ^ 3 + 3 * ((-39 : ℚ), (5 : ℚ)).2 ^ 3
      = ((-36 : ℚ), (-16 : ℚ)).1 ^ 3 + 3 * ((-36 : ℚ), (-16 : ℚ)).2 ^ 3 := by norm_num
  have := hinj hcoll
  simp only [Prod.mk.injEq] at this
  norm_num at this

/-- The witness `n = 3` lies strictly below the corpus threshold, so it is excluded only by the
tower bound (checked symbolically: `x < 2 ^ x`, never by evaluating the tower). -/
theorem three_lt_threshold : 3 < (fun x : ℕ => 2 ^ x)^[6] 421 := by
  have hid : id ≤ (fun x : ℕ => 2 ^ x) := fun x => (Nat.lt_two_pow_self).le
  have := Function.id_le_iterate_of_id_le hid 6 421
  simp only [id] at this
  omega

/-- Sanity: the corpus `Statement` is exactly `InjectiveFrom 421`, and it implies the mutant (b)
restricted to the tower range, i.e. the mutants weaken exactly one hypothesis each. -/
theorem statement_restricts_mutant_b (hS : FueterPolyaExplicit.Statement) :
    ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] 421 ≤ n →
      Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n := hS

end IntraBridges.MutantFueterPolya

#print axioms IntraBridges.MutantFueterPolya.mutant_a_false
#print axioms IntraBridges.MutantFueterPolya.mutant_a_false_at_421
#print axioms IntraBridges.MutantFueterPolya.collision_n3
#print axioms IntraBridges.MutantFueterPolya.mutant_b_false
#print axioms IntraBridges.MutantFueterPolya.three_lt_threshold
#print axioms IntraBridges.MutantFueterPolya.statement_restricts_mutant_b
