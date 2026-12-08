import Mathlib

-- ===== corpus: EffectiveMordell.lean sha256=ce2d991133cb7bb241af7d03752acc94153e3a9bbf44dcb7d242ba00b6bf226a (verbatim; imports + sorry statement removed) =====

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveMordell

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

noncomputable section
namespace Arithmetic.PlaneModel
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1
end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

end

noncomputable section
namespace Arithmetic.CurveHeights
open NumberField Polynomial

def Plane : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      AbcStatement.absoluteLogHeight (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

end Arithmetic.CurveHeights

end

noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace SmoothCurve
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : SmoothCurve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (constants C.hom).toAlgebra

def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, formsOn F (localRing x)

def genus : ℕ := finrank F C.forms

end SmoothCurve
end Arithmetic

end

namespace Arithmetic.SmoothCurve
open PlaneModel MvPolynomial IntermediateField

def PlaneGenus : Prop := ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers, HasLargeHeight G ↔ Irreducible G ∧
  ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field), Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

end Arithmetic.SmoothCurve

def Statement : Prop :=
  Arithmetic.CurveHeights.Plane ∧ Arithmetic.SmoothCurve.PlaneGenus

open Arithmetic Arithmetic.PlaneModel MvPolynomial IntermediateField in
def HasModel (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop := Irreducible G ∧
  ∃ (C : SmoothCurve AlgebraicNumbers) (x y : C.field), Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus

open NumberField Polynomial in
def JointStatement : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* Arithmetic.PlaneModel.AlgebraicNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    HasModel (MvPolynomial.map i G) → (∀ m, AbcStatement.absoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      AbcStatement.absoluteLogHeight (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) * (1 + H + Real.log |(discr K : ℝ)|) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)


end EffectiveMordell
-- ===== end corpus: EffectiveMordell.lean =====

-- ===== corpus: MordellPlaneCurves.lean sha256=c13055d5ae5ec9e3734edc6b80d12c4aab876976b381642a136bb65ffc3b9b47 (verbatim; imports + sorry statement removed) =====

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

namespace MordellPlaneCurves

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

end

noncomputable section

namespace Arithmetic.PlaneModel

open NumberField MvPolynomial IntermediateField Module

open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section

variable (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]

def Place := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1}

def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Place Ω →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω) (g : ℕ),
    Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus Ω g

end Arithmetic.PlaneModel

end

namespace ExplicitBounds.CurveHeights

open NumberField Module Arithmetic AbcStatement

def mordell_height_max_le : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel.AlgebraicNumbers) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel.HasLargeHeight (MvPolynomial.map i G)) (hη : ∀ m, absoluteLogHeight (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0),
    max (absoluteLogHeight x) (absoluteLogHeight y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K)

end ExplicitBounds.CurveHeights

def Statement : Prop :=
  ExplicitBounds.CurveHeights.mordell_height_max_le


end MordellPlaneCurves
-- ===== end corpus: MordellPlaneCurves.lean =====

-- ===== bridge (hand-written, 0 sorry) =====
/-!
# Bridge I2: `EffectiveMordell` ⟷ `MordellPlaneCurves`

`EffectiveMordell.Arithmetic.CurveHeights.Plane` (bound `∀ j : Fin 2` for a point `P`, degree `d`
given with `finrank ℚ K = d`) is logically EQUIVALENT to
`MordellPlaneCurves.Statement` (bound on `max (h x) (h y)`, degree written `finrank ℚ K`).
The two files' `HasLargeHeight`, `Place`, `Genus` and `absoluteLogHeight` are distinct constants
with identical bodies; they are identified by definitional unfolding (`exact`).
-/

namespace IntraBridges.I2

theorem plane_to_mordellPlaneCurves (h : EffectiveMordell.Arithmetic.CurveHeights.Plane) :
    MordellPlaneCurves.Statement := by
  intro δ K _ _ i G η hδ hG hη x y hxy
  have hG' : EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G) := hG
  have hη' : ∀ m, EffectiveMordell.AbcStatement.absoluteLogHeight (G.coeff m) ≤ η := hη
  have key := h (Module.finrank ℚ K) δ K i G η rfl hδ hG' hη' ![x, y] hxy
  exact max_le (key 0) (key 1)

theorem mordellPlaneCurves_to_plane (h : MordellPlaneCurves.Statement) :
    EffectiveMordell.Arithmetic.CurveHeights.Plane := by
  intro d δ K _ _ i G H hd hδ hG hH P hP j
  subst hd
  have hPeq : (![P 0, P 1] : Fin 2 → K) = P := by
    ext k; fin_cases k <;> rfl
  have hP' : MvPolynomial.eval ![P 0, P 1] G = 0 := by rw [hPeq]; exact hP
  have hG' : MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight (MvPolynomial.map i G) := hG
  have hH' : ∀ m, MordellPlaneCurves.AbcStatement.absoluteLogHeight (G.coeff m) ≤ H := hH
  have key := h δ K i G H hδ hG' hH' (P 0) (P 1) hP'
  fin_cases j
  · exact le_trans (le_max_left _ _) key
  · exact le_trans (le_max_right _ _) key

theorem plane_iff_mordellPlaneCurves :
    EffectiveMordell.Arithmetic.CurveHeights.Plane ↔ MordellPlaneCurves.Statement :=
  ⟨plane_to_mordellPlaneCurves, mordellPlaneCurves_to_plane⟩

/-- Corpus-level implication: the full `EffectiveMordell.Statement` implies `MordellPlaneCurves`. -/
theorem effectiveMordell_to_mordellPlaneCurves (h : EffectiveMordell.Statement) :
    MordellPlaneCurves.Statement :=
  plane_to_mordellPlaneCurves h.1

end IntraBridges.I2

#print axioms IntraBridges.I2.plane_to_mordellPlaneCurves
#print axioms IntraBridges.I2.mordellPlaneCurves_to_plane
#print axioms IntraBridges.I2.plane_iff_mordellPlaneCurves
#print axioms IntraBridges.I2.effectiveMordell_to_mordellPlaneCurves
