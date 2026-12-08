import Mathlib

-- ===== corpus: BombieriLangHypersurface.lean sha256=656d1e474e1d75ad4d2750290beeb145f9e67e87819948add4e20e280a4d5e2b (verbatim; imports + sorry statement removed) =====

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace BombieriLangHypersurface

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective

end ProjVariety

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧ ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

end

namespace Arithmetic.DivisorialModels

open NumberField Module MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm Arithmetic.VojtaInequality.SchemeSetting

def OneHypersurface (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        EffectiveForm.Bounded (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0

end Arithmetic.DivisorialModels

namespace Arithmetic.ProjectiveHeights

open NumberField Module MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.EffectiveForm Arithmetic.VojtaInequality.SchemeSetting

def GeneralOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPoint x →
        x b = 0 ∨ (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def OneHypersurfaceOver (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      IsGeneralType k V.functionField n → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        EffectiveForm.Bounded (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0

end Arithmetic.ProjectiveHeights

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial Module

def SizedDataExist : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), IsGeneralType k V.functionField n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.functionField) (g₀ : ℕ), ∀ g, g₀ ≤ g →
      let w := indeterminateValues V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧ (∀ o, EffectiveForm.AlgOfSize g t (w o)) ∧
        (∀ i, EffectiveForm.QuotOfSize g w (f i)) ∧ BigDivisorial k m t f

end Arithmetic.VojtaInequality.SchemeSetting

def WithForms : Prop := Arithmetic.DivisorialModels.OneHypersurface fun g => ack 17 (g + 5)

def FromEquations : Prop :=
  (Arithmetic.ProjectiveHeights.GeneralOver fun g => ack 19 (g + 6)) ∧
    Arithmetic.ProjectiveHeights.OneHypersurfaceOver fun g => ack 19 (g + 6)

def Statement : Prop := WithForms ∧ FromEquations ∧ Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist


end BombieriLangHypersurface
-- ===== end corpus: BombieriLangHypersurface.lean =====

-- ===== corpus: BombieriLangConjecture.lean sha256=9ce019f156c1238c39ead5dfc1f3d694288314fb43ce786f49dcdb7d1b4f16be (verbatim; imports + sorry statement removed) =====

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace BombieriLangConjecture

namespace Arithmetic.VojtaInequality.EffectiveForm

open MvPolynomial

def Bounded (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def Exceptional (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded e H ∧ aeval t H = 0

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y

def QuotOfSize (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded g a ∧ Bounded g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

end Arithmetic.VojtaInequality.EffectiveForm

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial

structure ProjVariety (k : Type) [Field k] where
  M : ℕ
  ideal : Ideal (MvPolynomial (Fin (M + 1)) k)
  [isPrime : ideal.IsPrime]
  homogeneous : ∀ p ∈ ideal, ∀ d, homogeneousComponent d p ∈ ideal
  relevant : ∃ b, X b ∉ ideal

attribute [instance] ProjVariety.isPrime

namespace ProjVariety

variable {k : Type} [Field k] (V : ProjVariety k)

abbrev FracField : Type := FractionRing (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal)

noncomputable def coord (i : Fin (V.M + 1)) : V.FracField :=
  algebraMap _ V.FracField (Ideal.Quotient.mk V.ideal (X i))

noncomputable def functionField : IntermediateField k V.FracField :=
  IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coord i / V.coord j}

def IsPoint {F : Type} [Field F] [Algebra k F] (x : Fin (V.M + 1) → F) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ V.ideal, aeval x p = 0

def PointsNotDense (F : Type) [Field F] [Algebra k F] : Prop :=
  ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
    ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x G = 0

instance [CharZero k] : CharZero V.functionField :=
  charZero_of_injective_algebraMap (algebraMap k V.functionField).injective

end ProjVariety

structure Model (k K : Type) [Field k] [Field K] [Algebra k K] where
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤

variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)

variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))

def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)

variable (K) in
def HasTrdeg (n : ℕ) : Prop := ∃ s : Fin n → K, IsTranscendenceBasis k s

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) k, P ≠ 0 → O.valuation (aeval z P) = 1

def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

variable (K) in
def IsGeneralType (n : ℕ) : Prop :=
  HasTrdeg k K n ∧ ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

end Arithmetic.VojtaInequality.SchemeSetting

namespace Arithmetic.VojtaInequality.SchemeSetting

open MvPolynomial Module

def BombieriLang : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), 0 < n →
    IsGeneralType k V.functionField n →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.PointsNotDense F

end Arithmetic.VojtaInequality.SchemeSetting

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

namespace Arithmetic.VojtaInequality.SchemeSetting

open NumberField Module MvPolynomial Arithmetic.VojtaInequality.EffectiveForm

def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧ ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)

def BombieriLangWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField),
    let w := indeterminateValues V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPoint x → x b ≠ 0 →
        (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.VojtaInequality.SchemeSetting

end

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality Arithmetic.VojtaInequality.SchemeSetting NumberField Module

namespace Arithmetic.Special

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IsPointOf (Y : Model k K) {F : Type} [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 → aeval y G = 0

end Arithmetic.Special

end

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic

def HyperbolicFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
    ∀ z w i j, f z i * f w j = f z j * f w i) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

end Arithmetic.Hyperbolic

end

noncomputable section

open MvPolynomial Arithmetic.VojtaInequality.SchemeSetting Filter CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic.Log

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def OffBoundary (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) : Prop :=
  ∀ b, x b ≠ 0 → (∀ i, x i / x b ∈ O) → ∃ l, 1 ≤ O.valuation (aeval x (g l) / x b ^ d)

def IsLogOn (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : PluriForm k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD k p (z a e) : PluriForm k K p m)

def IsLogGeneralType (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (n : ℕ) : Prop := HasTrdeg k K n ∧
  ∃ (m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m), IndependentRatios k n m ω ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → IsLogOn g d x O (ω i)

def LangVojtaGenerated : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (Y : Model k K)
  (n s d : ℕ) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k), 0 < n → (⊤ : IntermediateField ℚ k).FG →
  (∀ l, (g l).IsHomogeneous d) → (∃ l, aeval Y.x (g l) ≠ 0) → IsLogGeneralType g d Y.x n →
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ aeval Y.x G ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (T : Finset F), (⊤ : IntermediateField k F).FG →
        {y : Projectivization F (Fin (Y.M + 1) → F) | Special.IsPointOf Y y.rep ∧ aeval y.rep G ≠ 0 ∧
          ∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → OffBoundary g d y.rep O}.Finite

end Arithmetic.Hyperbolic.Log

end

def BombieriLangBound : Prop :=
  Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ∧ Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith fun g => ack 17 (g + 5)

def LangVojtaFiniteness : Prop :=
  Arithmetic.Hyperbolic.Log.LangVojtaGenerated ∧ Arithmetic.Hyperbolic.HyperbolicFinite

def Statement : Prop :=
  BombieriLangBound ∧ LangVojtaFiniteness


end BombieriLangConjecture
-- ===== end corpus: BombieriLangConjecture.lean =====

-- ===== bridge (hand-written, 0 sorry) =====
/-!
# Bridge I6: `BombieriLangHypersurface.Statement` → `BombieriLangConjecture...SchemeSetting.BombieriLang`

The two files declare identical but distinct `ProjVariety` structures. `transport` copies the data
(`M`, `ideal`, `isPrime`, `homogeneous`, `relevant`); `functionField`, `IsGeneralType`, `IsPoint`
then agree by definitional unfolding. `SizedDataExist` gives the sized data `(θ, b, hb, m, T, f, g₀)`;
`WithForms` (`OneHypersurface`) at `g = g₀`, `d = finrank ℚ F`, `D = |discr F|` gives an integer
homogeneous `Ψ` with `map Ψ ∉ ideal` vanishing on all `F`-points, i.e. `PointsNotDense F`.
-/

namespace IntraBridges.I6

open MvPolynomial

abbrev PVC (k : Type) [Field k] :=
  BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k
abbrev PVH (k : Type) [Field k] :=
  BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k

/-- Copy a `ProjVariety` of the Conjecture file into the Hypersurface file. -/
def transport {k : Type} [Field k] (V : PVC k) : PVH k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem aeval_map_int {k F : Type} [Field k] [Field F] [Algebra k F] {N : ℕ} (x : Fin N → F)
    (Ψ : MvPolynomial (Fin N) ℤ) : aeval x (MvPolynomial.map (Int.castRingHom k) Ψ) = aeval x Ψ := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem withForms_sizedData_to_bombieriLang
    (hWF : BombieriLangHypersurface.WithForms)
    (hS : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang := by
  intro k _ _ V n hn hgen F _ _ _
  have hgenW : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType
      k (transport V).functionField n := hgen
  obtain ⟨θ, b, hb, m, T, f, g₀, hall⟩ := hS k (transport V) n hgenW
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall g₀ le_rfl
  obtain ⟨Ψ, e, hΨh, -, hΨn, hΨz⟩ := hWF g₀ k θ (transport V) b hb n m T f h1 h2 h3 h4 h5 h6 hn
    (Module.finrank ℚ F) (NumberField.discr F).natAbs
  refine ⟨MvPolynomial.map (Int.castRingHom k) Ψ, e, hΨh.map _, hΨn, ?_⟩
  intro x hx
  have hz := hΨz F le_rfl le_rfl x hx
  exact (aeval_map_int x Ψ).trans hz

theorem statement_to_bombieriLang
    (h : BombieriLangHypersurface.Statement) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang :=
  withForms_sizedData_to_bombieriLang h.1 h.2.2

end IntraBridges.I6

#print axioms IntraBridges.I6.withForms_sizedData_to_bombieriLang
#print axioms IntraBridges.I6.statement_to_bombieriLang
