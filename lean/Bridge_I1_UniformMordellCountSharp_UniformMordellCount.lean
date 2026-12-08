import Mathlib

-- ===== corpus: UniformMordellCount.lean sha256=9bc7b753e1190f9dcc3cfccf39de4b6b8d20393c76bd3db34edeb5b2646d1166 (verbatim; imports + sorry statement removed) =====

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformMordellCount

namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.CurveBounds
open Arithmetic.VojtaInequality.EffectiveForm Polynomial

def degreeBound : ℕ → ℕ := jump^[16] fun b => ack (4 * b + 21) (b + 5)

end Arithmetic.CurveBounds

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

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

open NumberField IsDedekindDomain

def UniformPoints (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  ENat.card C.Point ≤ G (C.genus + finrank ℚ F)

end SmoothCurve
end Arithmetic

end

def Statement : Prop :=
  Arithmetic.SmoothCurve.UniformPoints Arithmetic.CurveBounds.degreeBound


end UniformMordellCount
-- ===== end corpus: UniformMordellCount.lean =====

-- ===== corpus: UniformMordellCountSharp.lean sha256=1db181196e4639ca695b149fec110603ae04a3df9f9116caba7b37e355166a19 (verbatim; imports + sorry statement removed) =====

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformMordellCountSharp

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField

section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K}

structure IsModel (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K

def DegreeLe (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n
end Defs

def height {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, AbcStatement.absoluteLogHeight ((G.coeff i).coeff j)

end Corollaries.Curves

end

namespace Arithmetic.CurveBounds

def strongBound (g : ℕ) : ℕ := ack 18 (g + 5)

end Arithmetic.CurveBounds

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

def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

open NumberField IsDedekindDomain

def UniformPoints (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  ENat.card C.Point ≤ G (C.genus + finrank ℚ F)

end SmoothCurve
end Arithmetic

end

namespace Arithmetic.SmoothCurve
open Corollaries.Curves Module NumberField Polynomial

def UniformModel (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  G C.genus < ENat.card C.Point → ∃ (P : F[X][X]) (t y : C.field), IsModel P t y ∧ Corollaries.Curves.DegreeLe P (G C.genus) ∧
    height P ≤ G (C.genus + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.SmoothCurve

def Count : Prop :=
  Arithmetic.SmoothCurve.UniformPoints fun b => ack 11 (b + 5)

def Model : Prop :=
  Arithmetic.SmoothCurve.UniformModel Arithmetic.CurveBounds.strongBound

def Statement : Prop :=
  Count ∧ Model


end UniformMordellCountSharp
-- ===== end corpus: UniformMordellCountSharp.lean =====

-- ===== bridge (hand-written, 0 sorry) =====
/-!
# Bridge I1: `UniformMordellCountSharp` → `UniformMordellCount`

`UniformMordellCountSharp.Count` (point count `≤ ack 11 (b + 5)`) implies
`UniformMordellCount.Statement` (point count `≤ degreeBound b = (jump^[16] G₀) b` with
`G₀ b = ack (4 * b + 21) (b + 5)`), via the purely symbolic inequality
`ack 11 (b + 5) ≤ jump^[16] G₀ b` (no evaluation of `ack` or `jump`).
The two files' `SmoothCurve` structures are distinct but body-identical; `toSharp` maps one to
the other field by field, and `genus` / `Point` agree definitionally.
-/

namespace IntraBridges.I1

open UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm (jump)

/-- `G` strictly inflationary. -/
def StrictInfl (G : ℕ → ℕ) : Prop := ∀ b, b < G b

lemma iterate_ge_self {G : ℕ → ℕ} (hG : StrictInfl G) (k b : ℕ) : b ≤ G^[k] b :=
  Function.id_le_iterate_of_id_le (fun x => (hG x).le) k b

lemma le_iterate_succ {G : ℕ → ℕ} (hG : StrictInfl G) (k b : ℕ) : G b ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply]
  exact iterate_ge_self hG k (G b)

/-- One `jump` step dominates `G` pointwise. -/
lemma le_jump {G : ℕ → ℕ} (hG : StrictInfl G) (b : ℕ) : G b ≤ jump G b := by
  unfold jump
  have hpos : 1 ≤ G^[99] b := by
    have h1 : G b ≤ G^[99] b := le_iterate_succ hG 98 b
    have h2 := hG b
    omega
  obtain ⟨k, hk⟩ : ∃ k, G^[99] b = k + 1 := ⟨G^[99] b - 1, by omega⟩
  rw [hk]
  exact le_iterate_succ hG k b

lemma jump_strictInfl {G : ℕ → ℕ} (hG : StrictInfl G) : StrictInfl (jump G) :=
  fun b => lt_of_lt_of_le (hG b) (le_jump hG b)

/-- Iterated `jump` keeps strict inflation and dominates the seed. -/
lemma iterate_jump {G : ℕ → ℕ} (hG : StrictInfl G) :
    ∀ k : ℕ, StrictInfl (jump^[k] G) ∧ ∀ b, G b ≤ (jump^[k] G) b
  | 0 => ⟨hG, fun _ => le_rfl⟩
  | k + 1 => by
    obtain ⟨hk, hle⟩ := iterate_jump hG k
    rw [Function.iterate_succ_apply']
    exact ⟨jump_strictInfl hk, fun b => (hle b).trans (le_jump hk b)⟩

/-- Seed of `degreeBound`. -/
lemma seed_strictInfl : StrictInfl fun b => ack (4 * b + 21) (b + 5) :=
  fun b => lt_of_lt_of_le (by omega) (lt_ack_right (4 * b + 21) (b + 5)).le

/-- The arithmetic core of I1: `ack 11 (b+5) ≤ jump^[16] (ack (4b+21) (b+5))`. -/
theorem ack11_le_degreeBound (b : ℕ) :
    ack 11 (b + 5) ≤ UniformMordellCount.Arithmetic.CurveBounds.degreeBound b := by
  have h := (iterate_jump seed_strictInfl 16).2 b
  have h0 : ack 11 (b + 5) ≤ ack (4 * b + 21) (b + 5) := ack_le_ack (by omega) le_rfl
  exact h0.trans h

/-- Field-by-field map between the two files' `SmoothCurve` structures. -/
noncomputable def toSharp {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve F where
  X := C.X
  hom := C.hom
  smooth := C.smooth
  proper := C.proper
  integral := C.integral

theorem genus_toSharp {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) :
    (toSharp C).genus = C.genus := rfl

theorem card_point_toSharp {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) :
    ENat.card (toSharp C).Point = ENat.card C.Point := rfl

/-- I1 (main): the sharp count implies the original uniform count. -/
theorem count_to_uniformMordellCount (h : UniformMordellCountSharp.Count) :
    UniformMordellCount.Statement := by
  intro F _ _ C hg
  have hg' : 2 ≤ (toSharp C).genus := by rw [genus_toSharp]; exact hg
  have h1 := h F (toSharp C) hg'
  rw [card_point_toSharp, genus_toSharp] at h1
  refine h1.trans ?_
  exact_mod_cast ack11_le_degreeBound (C.genus + Module.finrank ℚ F)

/-- Corpus-level form: `UniformMordellCountSharp.Statement ⇒ UniformMordellCount.Statement`. -/
theorem sharp_to_uniformMordellCount (h : UniformMordellCountSharp.Statement) :
    UniformMordellCount.Statement :=
  count_to_uniformMordellCount h.1

end IntraBridges.I1

#print axioms IntraBridges.I1.ack11_le_degreeBound
#print axioms IntraBridges.I1.genus_toSharp
#print axioms IntraBridges.I1.count_to_uniformMordellCount
#print axioms IntraBridges.I1.sharp_to_uniformMordellCount
