import Mathlib

/-!
# Kernel check: is Mathlib's `Height.logHeight₁` absolute or relative?

Toolchain: Lean v4.34.0-rc2, Mathlib rev bbcd1968ee6950abe88b85dba6995da346c4b2a8.

Verdict proved below: on a number field `K`, `Height.logHeight₁ (2 : K) = [K:ℚ] * log 2`.
So `logHeight₁` is the RELATIVE height (it scales with the degree); dividing by
`finrank ℚ K` gives the absolute (field-independent) Weil height.
-/

set_option autoImplicit false

#print Height.logHeight₁
#print Height.mulHeight₁
#print Height.logHeight
#print Height.mulHeight
#print Height.totalWeight
#print NumberField.absMulHeight₁

namespace IntraBridges.HeightNormalization

open NumberField Height Real

/-- Finite places do not see natural numbers: `v n ≤ 1`. -/
lemma finitePlace_natCast_le_one {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (n : ℕ) :
    v (n : K) ≤ 1 := by
  have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
  have h : v (((n : ℤ) : K)) ≤ 1 :=
    hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
  simpa using h

/-- Main kernel fact: the relative height of `n ≥ 1` on a number field `K` is `[K:ℚ] * log n`. -/
theorem logHeight₁_natCast_eq_finrank_mul (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n) :
    logHeight₁ ((n : ℕ) : K) = (Module.finrank ℚ K : ℝ) * Real.log n := by
  rw [NumberField.logHeight₁_eq]
  have hfin : (∑ᶠ v : FinitePlace K, log⁺ (v ((n : ℕ) : K))) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    have h1 := finitePlace_natCast_le_one v n
    have h0 : 0 ≤ v ((n : ℕ) : K) := apply_nonneg v _
    rw [Real.posLog_eq_log_max_one h0, max_eq_left h1, Real.log_one]
  have hinf : ∀ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v ((n : ℕ) : K)) = v.mult * Real.log n := by
    intro v
    rw [InfinitePlace.map_natCast]
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg n)]; exact_mod_cast hn
    rw [Real.posLog_eq_log this]
  rw [hfin, add_zero, Finset.sum_congr rfl (fun v _ => hinf v), ← Finset.sum_mul]
  congr 1
  have := InfinitePlace.sum_mult_eq (K := K)
  exact_mod_cast this

/-- Same statement for the tuple height `Height.logHeight ![n, 1]` (projective point `(n : 1)`). -/
theorem logHeight_pair_eq_finrank_mul (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n) :
    logHeight ![((n : ℕ) : K), 1] = (Module.finrank ℚ K : ℝ) * Real.log n := by
  rw [logHeight_eq_log_mulHeight, ← mulHeight₁_eq_mulHeight, ← logHeight₁_eq_log_mulHeight₁]
  exact logHeight₁_natCast_eq_finrank_mul K n hn

/-- Over `ℚ` the value is `log 2` (Mathlib lemma, cross-check of the degree-1 case). -/
theorem logHeight₁_two_rat : logHeight₁ ((2 : ℕ) : ℚ) = Real.log 2 := by
  have := Rat.logHeight₁_natCast 2
  simpa using this

/-- Concrete quadratic field: `ℚ(ζ₄) = ℚ(i)`, degree 2 (non-vacuity witness). -/
instance neZero_four_rat : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩

abbrev QuadField : Type := CyclotomicField 4 ℚ

example : NumberField QuadField := inferInstance

theorem finrank_quadField : Module.finrank ℚ QuadField = 2 := by
  have : IsCyclotomicExtension {4} ℚ QuadField := CyclotomicField.isCyclotomicExtension 4 ℚ
  have h := IsCyclotomicExtension.finrank (n := 4) QuadField
    (Polynomial.cyclotomic.irreducible_rat (by norm_num))
  rw [h]
  decide

/-- RELATIVE: `logHeight₁ 2 = 2 log 2` in `ℚ(i)` but `= log 2` in `ℚ`. -/
theorem logHeight₁_two_quad : logHeight₁ ((2 : ℕ) : QuadField) = 2 * Real.log 2 := by
  rw [logHeight₁_natCast_eq_finrank_mul QuadField 2 (by norm_num), finrank_quadField]
  norm_num

theorem logHeight₁_not_absolute :
    logHeight₁ ((2 : ℕ) : QuadField) ≠ logHeight₁ ((2 : ℕ) : ℚ) := by
  rw [logHeight₁_two_quad, logHeight₁_two_rat]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Alpoge's `absoluteLogHeight x := logHeight₁ x / finrank ℚ F` is field-independent on this
witness: both sides equal `log 2`. -/
theorem divided_height_agrees :
    logHeight₁ ((2 : ℕ) : QuadField) / Module.finrank ℚ QuadField
      = logHeight₁ ((2 : ℕ) : ℚ) / Module.finrank ℚ ℚ := by
  rw [logHeight₁_two_quad, logHeight₁_two_rat, finrank_quadField, Module.finrank_self]
  norm_num

/-- General form of the same invariance for every number field and every `n ≥ 1`. -/
theorem divided_height_natCast (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n) :
    logHeight₁ ((n : ℕ) : K) / Module.finrank ℚ K = Real.log n := by
  rw [logHeight₁_natCast_eq_finrank_mul K n hn]
  have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  field_simp

end IntraBridges.HeightNormalization

#print axioms IntraBridges.HeightNormalization.logHeight₁_natCast_eq_finrank_mul
#print axioms IntraBridges.HeightNormalization.logHeight_pair_eq_finrank_mul
#print axioms IntraBridges.HeightNormalization.finrank_quadField
#print axioms IntraBridges.HeightNormalization.logHeight₁_not_absolute
#print axioms IntraBridges.HeightNormalization.divided_height_agrees
#print axioms IntraBridges.HeightNormalization.divided_height_natCast
