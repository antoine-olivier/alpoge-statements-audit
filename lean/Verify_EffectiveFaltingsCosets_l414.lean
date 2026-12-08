import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveFaltingsCosets

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

structure Charts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j →
    value P _ (ratio j k) = value P _ (ratio j i) * value P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.Point e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value P.left (domain j) s = p.eval₂ e fun i =>
      value P.left _ (ratio j i)

def Charts.Coordinates {A : AbelianVariety K} (c : A.Charts m)
    (P : A.Point (algebraMap K Algebraic))
    (y : Fin m → Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

end AbelianVariety

end AbelianSetting

namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def jump (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

end Arithmetic.VojtaInequality.EffectiveForm

noncomputable section
namespace Arithmetic.AmpleCotangent
open NumberField Height Module MvPolynomial
variable {F : Type} [Field F] {r : ℕ} {ι : Type}

def Tangent (ρ : ι → MvPolynomial (Fin (r + 1)) F) {L : Type} [Field L] [Algebra F L] (x y : Fin (r + 1) → L) : Prop :=
  x ≠ 0 ∧ ∀ i, aeval x (ρ i) = 0 ∧ ∑ l, y l * aeval x (pderiv l (ρ i)) = 0

end Arithmetic.AmpleCotangent

end

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

def specialise {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

end Corollaries.GeneratedCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic.AmpleCotangent
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Homogeneous {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def Interior (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

def logValue (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

structure LogForms (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  radial : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → Interior Λ x →
    ∀ a b, x b ≠ 0 → logValue M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), Tangent ρ x y → Interior Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 → logValue M (c a b) (Λ b) b x y = logValue M (c a b') (Λ b') b' x y

namespace LogForms
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)

def InChart (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

def value (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

def Spanning : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart o x →
    ∀ D : Derivation k L L, (∀ a, ω.value a o x D = 0) → ∀ l, D (x l) = 0

def Closed : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.value a o x D') - D' (ω.value a o x D) = ω.value a o x (⁅D, D'⁆ : Derivation k L L)

def boundaryCount {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def Point (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ Interior ω.Λ P.rep}

def Point.Has {ω : LogForms ρ} {L : Type} [Field L] [Algebra k L] (P : ω.Point L) (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

def Point.On {ω : LogForms ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (P : ω.Point L)
    (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0

structure GroupLaw where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.Point L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y, P.Has x → Q.Has y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y, P.Has x → Q.Has y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 → ((group L).sub P Q).Has fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.Point L) x y z o o' o'', P.Has x → Q.Has y →
    ((group L).sub P Q).Has z → ω.InChart o x → ω.InChart o' y → ω.InChart o'' z →
      ∀ a (D : Derivation k L L), ω.value a o'' z D = ω.value a o x D - ω.value a o' y D

def GroupLaw.Point {ω : LogForms ρ} (_ : ω.GroupLaw) (L : Type) [Field L] [Algebra k L] : Type := ω.Point L

instance {ω : LogForms ρ} (G : ω.GroupLaw) (L : Type) [Field L] [Algebra k L] : AddCommGroup (G.Point L) :=
  G.group L

end LogForms

def Sized (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, Arithmetic.VojtaInequality.EffectiveForm.Bounded g q ∧ GeneratedCotangent.specialise θ q = p

def DataOfSize (g : ℕ) [NumberField k] (θ : k) [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : LogForms ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Arithmetic.VojtaInequality.EffectiveForm.Bounded g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧ (∀ i, Sized g θ (ρ i)) ∧ ∀ a b l, Sized g θ (ω.c a b l)

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

namespace LogForms
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)
  {K : Type} [Field K] [Algebra k K]

def IsGenericPoint (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.InChart o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.Point L) (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
      q.IsHomogeneous m → aeval ξ q = 0 → aeval P.1.rep q = 0

end LogForms

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']

namespace LogForms

def Point.Specialises (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.Point K) (p : ω.Point L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0

end LogForms

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def LogForms.GroupLaw.SizedSubgroup {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ) {E : Type} [Field E] [Algebra k E]
    (H : AddSubgroup (G.Point E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ : G.Point L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.Has b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l, Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize g (fun t : T => b t) (b l)) ∧
    ∀ p : G.Point E, p ∈ H ↔ δ.Specialises E p

def LogForms.GroupLaw.LawsOfSize {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, Arithmetic.VojtaInequality.EffectiveForm.Bounded g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def CosetListWith (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.Spanning →
    ω.Closed → DataOfSize g θ ρ ω → G.LawsOfSize g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsGenericPoint o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous σ → (∀ i, Sized g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
      P.Has (fun l => algebraMap F E (z l)) → P.On σ →
      ∃ (H : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.SizedSubgroup (A g) H ∧ Q.Has (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).On σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.boundaryCount z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries.LogCotangent

end

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def coeffHeight {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

def CosetsUniform (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.Spanning →
    ω.Closed → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, Homogeneous σ →
    Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g → (∀ i, (ρ i).totalDegree ≤ g) →
    (∀ i, (σ i).totalDegree ≤ g) →
    ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
      P.Has (fun l => algebraMap F E (z l)) → P.On σ →
      (∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).On σ) ∨
        logHeight z ≤ A g * (ω.boundaryCount z + ∑ i, coeffHeight (ρ i) + ∑ i, coeffHeight (σ i) +
          ∑ a, ∑ b, ∑ l, coeffHeight (ω.c a b l)) + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries.LogCotangent

end

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent

def AbelianVariety.Charts.IsLawOn {F : Ground} {A : AbelianVariety F} {r n : ℕ} (c : A.Charts (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.Point (algebraMap F Algebraic)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.Coordinates P x →
    c.Coordinates Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.Coordinates (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def OffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F), c.Coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AdditionLawsExist : Prop :=
  ∀ (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ ∧
      (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) ∧ c.IsLawOn X law

end AbelianSetting

namespace Arithmetic.ConstantTuple

def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)

end Arithmetic.ConstantTuple

namespace Arithmetic.BoundConstants.ConstantFamily

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def comparisonConstantDiagonal (k : ℕ) : ℕ := comparisonConstant (k ^ 2) k k

end Arithmetic.BoundConstants.ConstantFamily

namespace Arithmetic.BoundConstants

def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)

def constantM (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2

def derivativeConstant (D P : ℕ → ℕ) : ℕ → ℕ := constantH (constantC (constantM D P))

end Arithmetic.BoundConstants

namespace Arithmetic.BoundConstants

def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant

end Arithmetic.BoundConstants

namespace Arithmetic

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3

def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5

def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5

def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k)

end Arithmetic

namespace Arithmetic.VojtaInequality.EffectiveForm

def baseBound (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)

def vojtaBound (B blockSize : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B blockSize)

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaEffective

open Arithmetic Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm

def vojtaConst : ℕ → ℕ := vojtaBound BoundConstants.constantZero blockSize

end Arithmetic.VojtaEffective

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent

def AbelianVariety.Charts.IsCutOut {F : Ground} {A : AbelianVariety F} {r : ℕ} (c : A.Charts (r + 1)) (e : ℕ)
    (S : Set (A.Point (algebraMap F Algebraic))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) Algebraic), Homogeneous τ ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → Algebraic, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.Coordinates b y)

def OffCutCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.Charts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous σ →
    (∀ y : Fin (r + 1) → Algebraic, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.Coordinates P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.Point (algebraMap F Algebraic)) (z : Fin (r + 1) → F), c.Coordinates P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.Point (algebraMap F Algebraic)), Infinite H ∧ c.IsCutOut (e g) H ∧
        c.IsCutOut (e g) ((P * ·) '' H) ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting

def ExplicitWith (V : ℕ → ℕ) : Prop :=
  (∀ j : ℕ, Computable (Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V)) ∧
  (∀ j b : ℕ, Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V b ≤ ack (12 + j) (b + 5)) ∧
  AbelianSetting.AdditionLawsExist ∧
  (AbelianSetting.OffCosetsWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V) fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V (g + d)) ∧
  (Corollaries.LogCotangent.CosetsUniform (Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V) fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V (g + d)) ∧
  Corollaries.LogCotangent.CosetListWith (Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V) fun g d => Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V (g + d)

def AckermannBounds : Prop :=
  (AbelianSetting.OffCosetsWith (fun g => ack 17 (g + 5)) fun g d => ack 17 (g + d + 5)) ∧
  Corollaries.LogCotangent.CosetListWith (fun g => ack 18 (g + 5)) fun g d => ack 18 (g + d + 5)

def CutOutInWeight : Prop :=
  AbelianSetting.OffCutCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2)

def Statement : Prop :=
  ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧ AckermannBounds ∧ CutOutInWeight


end EffectiveFaltingsCosets

/-! ## Verification of line 414 (2026-12-08)
Claim checked: `∀ j b, jump^[j] vojtaConst b ≤ ack (12 + j) (b + 5)` on the verbatim definitions above
(only the final `theorem statement` line, an unproved placeholder, was removed).
The sketch "`G ≤ ack m (· + 3)` implies `jump G ≤ ack (m+1) (· + 3)`" is false in general:
`jump (ack m)` grows like `ack (m+1) ∘ ack (m+1)`. The invariant used here is
`Q m G := ∀ b, G b ≤ (ack m)^[3] b`, preserved by `jump` from `m` to `m + 1` for `m ≥ 4`. -/

namespace VerifyL414

open EffectiveFaltingsCosets
open EffectiveFaltingsCosets.Arithmetic
open EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm
open EffectiveFaltingsCosets.Arithmetic.BoundConstants

/-! ### Part A: iterated Ackermann and the jump step -/

lemma iter_ack_eq (m x n : ℕ) : (ack m)^[n] (ack (m + 1) x) = ack (m + 1) (x + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, ack_succ_succ]

lemma iter_ack_le (m x n : ℕ) : (ack m)^[n] x ≤ ack (m + 1) (x + n) := by
  rw [← iter_ack_eq]; exact (ack_mono_right m).iterate n (lt_ack_right _ _).le

lemma iter_le_of_le {G f : ℕ → ℕ} (hf : Monotone f) (h : ∀ b, G b ≤ f b) :
    ∀ n b, G^[n] b ≤ f^[n] b
  | 0, _ => le_rfl
  | n + 1, b => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hf (iter_le_of_le hf h n b))

lemma ack40 : ack 4 0 = 13 := by rw [ack_succ_zero, ack_three]; norm_num
lemma ack41 : ack 4 1 = 65533 := by rw [ack_succ_succ, ack40, ack_three]; norm_num
lemma ack50 : ack 5 0 = 65533 := by rw [ack_succ_zero, ack41]
lemma ack42 : ack 4 2 = 2 ^ (65533 + 3) - 3 := by rw [ack_succ_succ, ack41, ack_three]

lemma four_mul_le_ack (m : ℕ) (hm : 3 ≤ m) (z : ℕ) : 4 * z ≤ ack m z := by
  have h1 : z < 2 ^ z := Nat.lt_two_pow_self
  have h2 : 2 ^ (z + 3) = 2 ^ z * 8 := by rw [pow_add]; norm_num
  have h3 : 4 * z ≤ ack 3 z := by rw [ack_three, h2]; omega
  exact h3.trans (ack_mono_left z hm)

/-- Invariant: `G` is bounded by three iterations of `ack m`. -/
def Q (m : ℕ) (G : ℕ → ℕ) : Prop := ∀ b, G b ≤ (ack m)^[3] b

lemma jump_step (m : ℕ) (hm : 4 ≤ m) (G : ℕ → ℕ) (hG : Q m G) : Q (m + 1) (jump G) := by
  intro b
  have hmono : Monotone ((ack m)^[3]) := (ack_mono_right m).iterate 3
  have hit : ∀ n x, G^[n] x ≤ ack (m + 1) (x + 3 * n) := fun n x => by
    refine (iter_le_of_le hmono hG n x).trans ?_
    rw [← Function.iterate_mul]; exact iter_ack_le m x (3 * n)
  have hN : G^[99] b ≤ ack (m + 1) (b + 297) := hit 99 b
  have h1 : G^[G^[99] b] b ≤ ack (m + 1) (b + 3 * G^[99] b) := hit _ b
  have hA : b + 297 < ack (m + 1) (b + 297) := lt_ack_right _ _
  have h2 : b + 3 * G^[99] b ≤ ack m (ack (m + 1) (b + 297)) := by
    have := four_mul_le_ack m (by omega) (ack (m + 1) (b + 297)); omega
  have h3 : ack m (ack (m + 1) (b + 297)) = ack (m + 1) (b + 298) :=
    (ack_succ_succ m (b + 297)).symm
  have h4 : b + 298 ≤ ack (m + 1) b := by
    have e1 : b + ack (m + 1) 0 ≤ ack (m + 1) (b + 0) :=
      (ack_strictMono_right (m + 1)).add_le_nat b 0
    have e2 : ack 5 0 ≤ ack (m + 1) 0 := ack_mono_left 0 (by omega)
    rw [ack50] at e2; simp only [Nat.add_zero] at e1; omega
  calc jump G b = G^[G^[99] b] b := rfl
    _ ≤ ack (m + 1) (b + 3 * G^[99] b) := h1
    _ ≤ ack (m + 1) (ack m (ack (m + 1) (b + 297))) := ack_mono_right _ h2
    _ = ack (m + 1) (ack (m + 1) (b + 298)) := by rw [h3]
    _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) := ack_mono_right _ (ack_mono_right _ h4)
    _ = (ack (m + 1))^[3] b := rfl

lemma jump_iter (G : ℕ → ℕ) (hG : Q 4 G) : ∀ i, Q (4 + i) (jump^[i] G)
  | 0 => by simpa using hG
  | i + 1 => by
    rw [Function.iterate_succ_apply', show 4 + (i + 1) = (4 + i) + 1 by omega]
    exact jump_step (4 + i) (by omega) _ (jump_iter G hG i)

/-! ### Part B: tower bounds, `T t y = 2^2^…^y` with `t` twos -/

def T (t y : ℕ) : ℕ := (fun x : ℕ => 2 ^ x)^[t] y

lemma e_mono : Monotone (fun x : ℕ => 2 ^ x) := fun _ _ h => Nat.pow_le_pow_right (by norm_num) h

lemma le_two_pow (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le

lemma two_mul_le_two_pow (u : ℕ) : 2 * u ≤ 2 ^ u := by
  induction u with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]; omega

lemma self_le_iter (k y : ℕ) : y ≤ (fun x : ℕ => 2 ^ x)^[k] y := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_two_pow _)

lemma T_le_T {t t' : ℕ} (h : t ≤ t') (y : ℕ) : T t y ≤ T t' y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold T; rw [Function.iterate_add_apply]
  exact (e_mono.iterate t) (self_le_iter k y)

lemma T_add3 (t a : ℕ) : T (t + 3) a = 2 ^ 2 ^ 2 ^ T t a := by
  unfold T; rw [add_comm, Function.iterate_add_apply]; rfl

lemma lift {x s s' a : ℕ} (h : x ≤ T s a) (hs : s ≤ s') : x ≤ T s' a := h.trans (T_le_T hs a)

lemma core {x y u : ℕ} (hx : x ≤ u) (hy : y ≤ u) :
    x + y ≤ 2 ^ 2 ^ 2 ^ u ∧ x * y ≤ 2 ^ 2 ^ 2 ^ u ∧ x ^ y ≤ 2 ^ 2 ^ 2 ^ u := by
  have h1 : x * y ≤ 2 ^ 2 ^ u := by
    calc x * y ≤ u * u := Nat.mul_le_mul hx hy
      _ ≤ 2 ^ u * 2 ^ u := Nat.mul_le_mul (le_two_pow u) (le_two_pow u)
      _ = 2 ^ (2 * u) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (two_mul_le_two_pow u)
  refine ⟨?_, h1.trans (le_two_pow _), ?_⟩
  · calc x + y ≤ 2 * u := by omega
      _ ≤ 2 ^ u := two_mul_le_two_pow u
      _ ≤ 2 ^ 2 ^ u := le_two_pow _
      _ ≤ 2 ^ 2 ^ 2 ^ u := le_two_pow _
  · calc x ^ y ≤ (2 ^ x) ^ y := Nat.pow_le_pow_left (le_two_pow x) y
      _ = 2 ^ (x * y) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ 2 ^ u := Nat.pow_le_pow_right (by norm_num) h1

lemma core' {x y L a : ℕ} (hx : x ≤ T L a) (hy : y ≤ T L a) :
    x + y ≤ T (L + 3) a ∧ x * y ≤ T (L + 3) a ∧ x ^ y ≤ T (L + 3) a := by
  rw [T_add3]; exact core hx hy

lemma add3 {x y L a : ℕ} (hx : x ≤ T L a) (hy : y ≤ T L a) : x + y ≤ T (L + 3) a :=
  (core' hx hy).1
lemma mul3 {x y L a : ℕ} (hx : x ≤ T L a) (hy : y ≤ T L a) : x * y ≤ T (L + 3) a :=
  (core' hx hy).2.1
lemma pow3 {x y L a : ℕ} (hx : x ≤ T L a) (hy : y ≤ T L a) : x ^ y ≤ T (L + 3) a :=
  (core' hx hy).2.2
lemma num' {c L a : ℕ} (h : c ≤ a) : c ≤ T L a := h.trans (T_le_T (Nat.zero_le L) a)

/-- Top-down tower bound: every arithmetic node costs 3 levels. Levels are matched by Lean's
`n + k =?= ?L + 3` offset unification, so no truncated subtraction appears. -/
syntax "tb" : tactic
macro_rules | `(tactic| tb) => `(tactic| with_reducible first
  | (apply num'; omega)
  | (apply lift; assumption; omega)
  | (refine pow3 ?_ ?_; tb; tb)
  | (refine mul3 ?_ ?_; tb; tb)
  | (refine add3 ?_ ?_; tb; tb))

lemma D_bound (a : ℕ) (ha : 100000 ≤ a) : ∀ s k, k ≤ T s a →
    ConstantFamily.comparisonConstantDiagonal k ≤ T (s + 200) a := by
  intro s k hk
  unfold ConstantFamily.comparisonConstantDiagonal ConstantFamily.comparisonConstant; dsimp only
  tb

macro_rules | `(tactic| tb) => `(tactic| with_reducible (refine D_bound _ ?_ _ _ ?_; omega; tb))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma Z_bound (a : ℕ) (ha : 100000 ≤ a) : ∀ s n, n ≤ T s a → constantZero n ≤ T (s + 2000) a := by
  intro s n hn
  unfold constantZero derivativeConstant constantH constantC constantM auxiliaryConstant
    ConstantTuple.constantSizeC
  tb

macro_rules | `(tactic| tb) => `(tactic| with_reducible (refine Z_bound _ ?_ _ _ ?_; omega; tb))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma B_bound (a : ℕ) (ha : 100000 ≤ a) : ∀ s j, j ≤ T s a → blockSize j ≤ T (s + 100) a := by
  intro s j hj
  unfold blockSize cRel normFormConstant primitiveElementConstant
  tb

macro_rules | `(tactic| tb) => `(tactic| with_reducible (refine B_bound _ ?_ _ _ ?_; omega; tb))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma term_bound (a : ℕ) (ha : 100000 ≤ a) : ∀ s j, j ≤ T s a →
    (constantZero (blockSize j) + 1) * (blockSize j + 1) ≤ T (s + 3000) a := by
  intro s j hj
  tb

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma base_shape (a b M s : ℕ) (ha : 100000 ≤ a) (hb : b ≤ T s a) (hM : M ≤ T s a) :
    (b + 2) ^ (b + 2) + (b + 1) * M ≤ T (s + 20) a := by
  tb

lemma e_le_ack3 (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  have h2 : 2 ^ (x + 3) = 2 ^ x * 8 := by rw [pow_add]; norm_num
  have : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  rw [ack_three, h2]; omega

lemma T_le_ack4 (L a : ℕ) : T L a ≤ ack 4 (a + L) :=
  (iter_le_of_le (ack_mono_right 3) e_le_ack3 L a).trans (iter_ack_le 3 a L)

lemma base_Q4 : Q 4 (baseBound constantZero blockSize) := by
  intro b
  have ha : 100000 ≤ b + 100000 := by omega
  have hterm : ∀ j ∈ Finset.range (b + 1),
      (constantZero (blockSize j) + 1) * (blockSize j + 1) ≤ T 3000 (b + 100000) := by
    intro j hj
    have hj' : j ≤ T 0 (b + 100000) := by
      show j ≤ b + 100000; simp only [Finset.mem_range] at hj; omega
    have := term_bound _ ha 0 j hj'
    rwa [Nat.zero_add] at this
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [Finset.card_range, smul_eq_mul] at hsum
  have hb : b ≤ T 3000 (b + 100000) := num' (by omega)
  have hbase : baseBound constantZero blockSize b ≤ T 3020 (b + 100000) := by
    unfold baseBound
    calc _ ≤ (b + 2) ^ (b + 2) + (b + 1) * T 3000 (b + 100000) := Nat.add_le_add_left hsum _
      _ ≤ T (3000 + 20) (b + 100000) := base_shape _ b _ 3000 ha hb le_rfl
  have h1 := T_le_ack4 3020 (b + 100000)
  have e1 : b + ack 4 0 ≤ ack 4 (b + 0) := (ack_strictMono_right 4).add_le_nat b 0
  have e2 : b + ack 4 2 ≤ ack 4 (b + 2) := (ack_strictMono_right 4).add_le_nat b 2
  rw [ack40] at e1; rw [ack42] at e2; simp only [Nat.add_zero] at e1
  have e3 : ack 4 (b + 2) ≤ ack 4 (ack 4 b) := ack_mono_right 4 (by omega)
  have e4 : (2 : ℕ) ^ 40 ≤ 2 ^ (65533 + 3) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have e5 : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  have e6 : b + 100000 + 3020 ≤ ack 4 (ack 4 b) := by omega
  calc baseBound constantZero blockSize b ≤ T 3020 (b + 100000) := hbase
    _ ≤ ack 4 (b + 100000 + 3020) := h1
    _ ≤ ack 4 (ack 4 (ack 4 b)) := ack_mono_right 4 e6
    _ = (ack 4)^[3] b := rfl

/-! ### Part C: the line-414 conjunct of `ExplicitWith vojtaConst` -/

theorem line414 : ∀ j b : ℕ, Arithmetic.VojtaInequality.EffectiveForm.jump^[j]
    Arithmetic.VojtaEffective.vojtaConst b ≤ ack (12 + j) (b + 5) := by
  intro j b
  have hV : Arithmetic.VojtaEffective.vojtaConst =
      jump^[7] (baseBound constantZero blockSize) := rfl
  rw [hV, ← Function.iterate_add_apply]
  have hQ : jump^[j + 7] (baseBound constantZero blockSize) b ≤ (ack (11 + j))^[3] b := by
    have := jump_iter _ base_Q4 (j + 7)
    rw [show 4 + (j + 7) = 11 + j by omega] at this
    exact this b
  refine hQ.trans ((iter_ack_le (11 + j) b 3).trans ?_)
  rw [show 11 + j + 1 = 12 + j by omega]
  exact ack_mono_right _ (by omega)

end VerifyL414

#print axioms VerifyL414.line414
