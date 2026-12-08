import Mathlib

-- ===== corpus: AbcInequalityRelative.lean sha256=1f5db0c4b60c98dcf3234e2df9cbca36893712fb734c7824cb16da05e023b185 (verbatim; imports + sorry statement removed) =====

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AbcInequalityRelative

namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module
variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end AbcStatement

namespace Arithmetic.RelativeForm
open NumberField Module AbcStatement

def RelativeAt (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

end Arithmetic.RelativeForm

namespace Arithmetic.FixedDegree
open AbcStatement NumberField

def AbcRelativeFixedDegree : Prop := ∀ r n : ℕ,
  RelativeForm.RelativeAt r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

end Arithmetic.FixedDegree

namespace Arithmetic.ConstantSlope
open NumberField Module

def AllFieldsAt (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcStatement.absoluteLogHeight x ≤ A * AbcStatement.logarithmicRadical x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E

def SlopeTwoWith (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E

def SlopeOneWith (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, AllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)

end Arithmetic.ConstantSlope

namespace Arithmetic.ConstantSlope

def SlopeTwoExplicit : Prop := SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)

def SlopeOneExplicit : Prop :=
  SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2))) (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2))) fun t => 2 ^ (2 ^ 13 * (t + 2))

end Arithmetic.ConstantSlope

def RelativeForm : Prop :=
  Arithmetic.FixedDegree.AbcRelativeFixedDegree

def AllDegrees : Prop :=
  Arithmetic.ConstantSlope.SlopeTwoExplicit ∧ Arithmetic.ConstantSlope.SlopeOneExplicit

def Statement : Prop :=
  RelativeForm ∧ AllDegrees


end AbcInequalityRelative
-- ===== end corpus: AbcInequalityRelative.lean =====

-- ===== corpus: AbcInequalityFields.lean sha256=6a7762e74cba930f011831e75bb0176ffcc625e4c64b9029047aaa6ad92db4c9 (verbatim; imports + sorry statement removed) =====

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityFields

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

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

open NumberField Real Module

def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C

end AbcStatement

end

section

namespace AbcStatement

def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end AbcStatement

end

namespace Arithmetic.FixedDegree

open AbcStatement NumberField

def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ, SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)

end Arithmetic.FixedDegree

namespace Arithmetic.AllDegreesForm.BoundedDegree

open NumberField Module AbcStatement

def InequalityFixedDegree : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  absoluteLogHeight x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x + (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))

end Arithmetic.AllDegreesForm.BoundedDegree

def Statement : Prop :=
  AbcStatement.SharpInequalityAllDegrees ∧
  Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
  Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree


end AbcInequalityFields
-- ===== end corpus: AbcInequalityFields.lean =====

-- ===== bridge (hand-written, 0 sorry) =====
/-!
# Bridge I5: `AbcInequalityRelative.Statement` → `AbcInequalityFields.Statement`

Three sub-lemmas:
* `relFixed_to_sharpFixed`: `AbcRelativeFixedDegree → SharpInequalityFixedDegree`, taking `k = ℚ`
  (`discr ℚ = 1`, `finrank ℚ ℚ = 1`, so the base-field error term collapses to `C`);
* `sharpFixed_to_sharpAll`: the constant `2^2^((d+3)!^160 (n+2)^2)` is below
  `2^2^2^((d+3)!^(80(d+1)) (n+2)^(d+1))`;
* `slopeOne_to_ineq`: `SlopeOneExplicit → InequalityFixedDegree` (`B t ≤ C t = tower 2 (2^16 (t+2))`,
  and the discriminant term is nonnegative).
-/

namespace IntraBridges.I5

theorem absH_eq {F : Type} [Field F] [NumberField F] (x : F) :
    AbcInequalityFields.AbcStatement.absoluteLogHeight x =
      AbcInequalityRelative.AbcStatement.absoluteLogHeight x := rfl

theorem rad_eq {F : Type} [Field F] [NumberField F] (x : F) :
    AbcInequalityFields.AbcStatement.logarithmicRadical x =
      AbcInequalityRelative.AbcStatement.logarithmicRadical x := rfl

theorem relFixed_to_sharpFixed
    (h : AbcInequalityRelative.Arithmetic.FixedDegree.AbcRelativeFixedDegree) :
    AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree := by
  intro d n F _ _ hd x hx0 hx1
  have key := h d n ℚ F hd x hx0 hx1
  have h1 : (NumberField.discr ℚ : ℝ) = 1 := by
    have := NumberField.discr_rat
    exact_mod_cast this
  have h2 : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  rw [h1, h2, hd] at key
  simp only [abs_one, Real.log_one, Nat.cast_one, zero_div, zero_add, add_zero, one_pow, mul_one] at key
  rw [absH_eq, rad_eq]
  exact key

theorem sq_le_two_pow (N : ℕ) (hN : 4 ≤ N) : N ^ 2 ≤ 2 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      _ ≤ 2 * m ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ m := by omega
      _ = 2 ^ (m + 1) := by ring

theorem exp_le (d n : ℕ) :
    (d + 3).factorial ^ 160 * (n + 2) ^ 2 ≤
      2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) := by
  set a := (d + 3).factorial with ha
  have ha3 : 3 ≤ a := le_trans (by omega) (Nat.self_le_factorial (d + 3))
  have hb : 2 ≤ n + 2 := by omega
  set N := a ^ 80 * (n + 2) with hNdef
  have hN4 : 4 ≤ N := by
    have h1 : a ≤ a ^ 80 := Nat.le_self_pow (by norm_num) a
    calc 4 ≤ 3 * 2 := by norm_num
      _ ≤ a * (n + 2) := Nat.mul_le_mul ha3 hb
      _ ≤ a ^ 80 * (n + 2) := Nat.mul_le_mul_right _ h1
  have hsq : a ^ 160 * (n + 2) ^ 2 = N ^ 2 := by
    rw [hNdef]; ring
  have hNM : N ≤ a ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) := by
    rw [hNdef]
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right (by omega) (by omega)
    · exact Nat.le_self_pow (by omega) _
  rw [hsq]
  calc N ^ 2 ≤ 2 ^ N := sq_le_two_pow N hN4
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hNM

theorem sharpFixed_to_sharpAll
    (h : AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree) :
    AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees := by
  intro d n F _ _ hd x hx0 hx1
  have key := h d n F hd x hx0 hx1
  have hle : (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) ≤
      (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (exp_le d n))
  have hle' : ((2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) ≤
      ((2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hle
  linarith

theorem aux_ineq (a r b k L P : ℝ) (hbk : b ≤ k) (hL : 0 ≤ L) (h : a ≤ r + b * L + k * P) :
    a ≤ r + k * (L + P) := by
  have := mul_le_mul_of_nonneg_right hbk hL
  linarith

theorem slopeOne_to_ineq
    (h : AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit) :
    AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree := by
  intro t F _ _ x hx0 hx1
  have key := h t F x hx0 hx1
  set L : ℝ := Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F with hL
  set P : ℝ := (1 + Real.log (Module.finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)) with hP
  have hL0 : 0 ≤ L := by
    rw [hL]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Real.log_nonneg
    have hd : (NumberField.discr F) ≠ 0 := NumberField.discr_ne_zero F
    have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs hd
    exact_mod_cast this
  have hP0 : 0 ≤ P := by
    rw [hP]
    apply pow_nonneg
    have := Real.log_natCast_nonneg (Module.finrank ℚ F)
    linarith
  have hBC : (2 ^ (2 ^ 13 * (t + 2)) : ℕ) ≤ (2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) := by
    apply Nat.pow_le_pow_right (by norm_num)
    calc 2 ^ 13 * (t + 2) ≤ 2 ^ 16 * (t + 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2 ^ (2 ^ 16 * (t + 2)) := (Nat.lt_two_pow_self).le
  have hBC' : ((2 ^ (2 ^ 13 * (t + 2)) : ℕ) : ℝ) ≤ ((2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) : ℝ) := by
    exact_mod_cast hBC
  have htower : (AbcInequalityFields.AbcStatement.tower 2 (2 ^ 16 * (t + 2)) : ℕ) =
      2 ^ 2 ^ (2 ^ 16 * (t + 2)) := rfl
  rw [absH_eq, rad_eq, htower]
  exact aux_ineq _ _ _ _ _ _ hBC' hL0 key

theorem relative_to_fields :
    AbcInequalityRelative.Statement → AbcInequalityFields.Statement := by
  rintro ⟨hrel, _, hone⟩
  have hfix := relFixed_to_sharpFixed hrel
  exact ⟨sharpFixed_to_sharpAll hfix, hfix, slopeOne_to_ineq hone⟩

end IntraBridges.I5

#print axioms IntraBridges.I5.relFixed_to_sharpFixed
#print axioms IntraBridges.I5.sharpFixed_to_sharpAll
#print axioms IntraBridges.I5.slopeOne_to_ineq
#print axioms IntraBridges.I5.relative_to_fields
