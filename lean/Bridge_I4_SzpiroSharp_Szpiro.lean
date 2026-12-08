import Mathlib

-- ===== corpus: SzpiroConjecture.lean sha256=5b263260bd27c4c5df723b5ad31f7bdfaf741e150e8454b59d168a8b76e0c77d (verbatim; imports + sorry statement removed) =====

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SzpiroConjecture

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace Arithmetic.ExplicitConstantsForm

open AbcStatement

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

def sharpConstant (d n : ℕ) : ℕ := tower (100 * (d + 1)) (d + n)

end Arithmetic.ExplicitConstantsForm

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def IsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

section NumberField

variable {F : Type} [Field F] [NumberField F]

def DivAt (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

def IntegralAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  DivAt v W.a₁ 0 ∧ DivAt v W.a₂ 0 ∧ DivAt v W.a₃ 0 ∧ DivAt v W.a₄ 0 ∧ DivAt v W.a₆ 0

def IsModelAt (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ IntegralAt v W'

noncomputable def minDiscOrd (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if minDiscOrd v W = 0 then 0
  else if ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 then 1
  else 2

noncomputable def logMinDisc (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logTameCond (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

end NumberField

section NumberFieldReduction

variable {F : Type} [Field F] [NumberField F]

end NumberFieldReduction

end Corollaries

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def szpiroIndex (m : ℕ) : ℕ := 36 * m + 40

def SzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def szpiroFieldSharpConst (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (szpiroIndex m) + 72

end Corollaries

namespace Corollaries.ConductorCount

open WeierstrassCurve

inductive KodairaSymbol where
  | typeI (n : ℕ)
  | typeII
  | typeIII
  | typeIV
  | typeIStar (n : ℕ)
  | typeIVStar
  | typeIIIStar
  | typeIIStar

def KodairaSymbol.componentCount : KodairaSymbol → ℕ
  | typeI n => max n 1
  | typeII => 1
  | typeIII => 2
  | typeIV => 3
  | typeIStar n => n + 5
  | typeIVStar => 7
  | typeIIIStar => 8
  | typeIIStar => 9

variable {p : ℕ} [Fact p.Prime]

def HasCoefficientOrders (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

def HasCuspAtOrigin (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

noncomputable def cubicDisc (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

def HasStarOrders (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  HasCoefficientOrders W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

def SatisfiesStarCondition (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

def IsTateForm (W : WeierstrassCurve ℤ_[p]) : KodairaSymbol → Prop
  | .typeI n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .typeII => HasCuspAtOrigin W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .typeIII => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .typeIV => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .typeIStar 0 => HasCoefficientOrders W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ cubicDisc W
  | .typeIStar (n + 1) => HasStarOrders W (n + 1) ∧ SatisfiesStarCondition W (n + 1)
  | .typeIVStar => HasCoefficientOrders W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .typeIIIStar => HasCoefficientOrders W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .typeIIStar => HasCoefficientOrders W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

def IsModelOf (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

def oggValues (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsModelOf W E ∧ IsTateForm W κ ∧
    f + κ.componentCount = W.Δ.valuation + 1}

noncomputable def conductorExponent (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues E)

noncomputable def conductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ conductorExponent (E.baseChange ℚ_[p])

end Corollaries.ConductorCount

namespace Corollaries

open AbcStatement Real Module NumberField Height UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm Classical

noncomputable def sizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

end Corollaries

def OverField : Prop :=
  Corollaries.SzpiroFieldSharpWith (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)

def ConstantComputable : Prop :=
  Computable₂ (Corollaries.szpiroFieldSharpConst Arithmetic.ExplicitConstantsForm.sharpConstant)

open AbcStatement Corollaries Corollaries.ConductorCount Real in
def OverRationals : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : IsGloballyMinimal W)
    (B : ℝ) (_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (conductor (W.baseChange ℚ))),
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12

def Statement : Prop :=
  OverField ∧
  ConstantComputable ∧
  OverRationals


end SzpiroConjecture
-- ===== end corpus: SzpiroConjecture.lean =====

-- ===== corpus: SzpiroConjectureSharp.lean sha256=b70a5b2689a0cc40611d3385f46158032b4e5c8c126905b7c6dcf4f3c2863bd9 (verbatim; imports + sorry statement removed) =====

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace SzpiroConjectureSharp

namespace AbcStatement

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

end AbcStatement

namespace Arithmetic.ExplicitConstantsForm

open AbcStatement

def integerConstant (n : ℕ) : ℕ := tower 3 (12 * n + 90)

end Arithmetic.ExplicitConstantsForm

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def IsGloballyMinimal (W : WeierstrassCurve ℤ) : Prop :=
  ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
    W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|

section NumberField

variable {F : Type} [Field F] [NumberField F]

def DivAt (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : Prop :=
  v.valuation F x ≤ WithZero.exp (-(n : ℤ))

def IntegralAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  DivAt v W.a₁ 0 ∧ DivAt v W.a₂ 0 ∧ DivAt v W.a₃ 0 ∧ DivAt v W.a₄ 0 ∧ DivAt v W.a₆ 0

def IsModelAt (v : HeightOneSpectrum (𝓞 F)) (W W' : WeierstrassCurve F) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange F, W' = C • W) ∧ IntegralAt v W'

noncomputable def minDiscOrd (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (n + 1)}

open scoped Classical in
noncomputable def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if minDiscOrd v W = 0 then 0
  else if ∃ W', IsModelAt v W W' ∧ ¬ DivAt v W'.Δ (minDiscOrd v W + 1) ∧ ¬ DivAt v W'.c₄ 1 then 1
  else 2

noncomputable def logMinDisc (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscOrd v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

noncomputable def logTameCond (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def jInv (W : WeierstrassCurve F) : F := W.c₄ ^ 3 / W.Δ

end NumberField

section NumberFieldReduction

variable {F : Type} [Field F] [NumberField F]

end NumberFieldReduction

end Corollaries

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module MeasureTheory

def twoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

noncomputable def curveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹

noncomputable def faltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (curveArea (W.map (Int.castRingHom ℂ)))

section NumberField

variable {F : Type} [Field F] [NumberField F]

noncomputable def naiveCurveHeight (W : WeierstrassCurve F) : ℝ :=
  logMinDisc W + (∑ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖)) / finrank ℚ F

end NumberField

end Corollaries

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

def SzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      logMinDisc W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def JInvariantHeightFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      absoluteLogHeight (jInv W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

def GeneralisedSzpiroFieldSharpWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      naiveCurveHeight W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (logTameCond W + log |(discr F : ℝ)| / d) + C d m

end Corollaries

namespace Corollaries.ConductorCount

open WeierstrassCurve

inductive KodairaSymbol where
  | typeI (n : ℕ)
  | typeII
  | typeIII
  | typeIV
  | typeIStar (n : ℕ)
  | typeIVStar
  | typeIIIStar
  | typeIIStar

def KodairaSymbol.componentCount : KodairaSymbol → ℕ
  | typeI n => max n 1
  | typeII => 1
  | typeIII => 2
  | typeIV => 3
  | typeIStar n => n + 5
  | typeIVStar => 7
  | typeIIIStar => 8
  | typeIIStar => 9

variable {p : ℕ} [Fact p.Prime]

def HasCoefficientOrders (W : WeierstrassCurve ℤ_[p]) (i₁ i₂ i₃ i₄ i₆ : ℕ) : Prop :=
  (p : ℤ_[p]) ^ i₁ ∣ W.a₁ ∧ (p : ℤ_[p]) ^ i₂ ∣ W.a₂ ∧ (p : ℤ_[p]) ^ i₃ ∣ W.a₃ ∧
    (p : ℤ_[p]) ^ i₄ ∣ W.a₄ ∧ (p : ℤ_[p]) ^ i₆ ∣ W.a₆

def HasCuspAtOrigin (W : WeierstrassCurve ℤ_[p]) : Prop :=
  (p : ℤ_[p]) ∣ W.a₃ ∧ (p : ℤ_[p]) ∣ W.a₄ ∧ (p : ℤ_[p]) ∣ W.a₆ ∧ (p : ℤ_[p]) ∣ W.b₂

noncomputable def cubicDisc (W : WeierstrassCurve ℤ_[p]) : ℤ_[p] :=
  W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆ + 18 * W.a₂ * W.a₄ * W.a₆ -
    27 * W.a₆ ^ 2

def HasStarOrders (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  HasCoefficientOrders W 1 1 ((n + 4) / 2) ((n + 5) / 2) (n + 3) ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₂

def SatisfiesStarCondition (W : WeierstrassCurve ℤ_[p]) (n : ℕ) : Prop :=
  if Odd n then ¬ (p : ℤ_[p]) ^ (n + 4) ∣ W.b₆
  else ¬ (p : ℤ_[p]) ^ (n + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆

def IsTateForm (W : WeierstrassCurve ℤ_[p]) : KodairaSymbol → Prop
  | .typeI n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .typeII => HasCuspAtOrigin W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .typeIII => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .typeIV => HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .typeIStar 0 => HasCoefficientOrders W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ cubicDisc W
  | .typeIStar (n + 1) => HasStarOrders W (n + 1) ∧ SatisfiesStarCondition W (n + 1)
  | .typeIVStar => HasCoefficientOrders W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .typeIIIStar => HasCoefficientOrders W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .typeIIStar => HasCoefficientOrders W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆

def IsModelOf (W : WeierstrassCurve ℤ_[p]) (E : WeierstrassCurve ℚ_[p]) : Prop :=
  ∃ C : VariableChange ℚ_[p], C • E = W.baseChange ℚ_[p]

def oggValues (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol), IsModelOf W E ∧ IsTateForm W κ ∧
    f + κ.componentCount = W.Δ.valuation + 1}

noncomputable def conductorExponent (E : WeierstrassCurve ℚ_[p]) : ℕ := sInf (oggValues E)

noncomputable def conductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ conductorExponent (E.baseChange ℚ_[p])

end Corollaries.ConductorCount

namespace Corollaries

open AbcStatement Real Module NumberField Height UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm Classical

noncomputable def sizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

end Corollaries

namespace Corollaries

open AbcStatement Corollaries.ConductorCount Real WeierstrassCurve CongruenceSubgroup
open scoped Classical

def nonsingularPoints {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) :
    Set (W.baseChange ℚ_[p]).toAffine.Point :=
  {P | ∀ x y h, P = .some x y h → ¬ (‖x‖ ≤ 1 ∧ ‖2 * y + W.a₁ * x + W.a₃‖ < 1 ∧
    ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1)}

noncomputable def localIndex {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) : ℕ :=
  (AddSubgroup.closure (nonsingularPoints W)).index

noncomputable def tamagawaProduct (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    localIndex (W.baseChange ℤ_[p])

end Corollaries

open Corollaries in
def OverField : Prop :=
  ∀ C, (C = fun d m : ℕ => 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72) →
    SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C

open AbcStatement Corollaries Corollaries.ConductorCount Real in
def OverRationals : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (_hΔ : W.Δ ≠ 0) (_hW : IsGloballyMinimal W)
    (B : ℝ) (_hB : B = sizeRoot (1 / ((n + 5 : ℕ) + 1)) (Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (conductor (W.baseChange ℚ))),
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ B ^ 12 ∧ faltingsHeightInt W ≤ log B ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * B ^ (12 / k : ℝ)

def Statement : Prop :=
  OverField ∧
  OverRationals


end SzpiroConjectureSharp
-- ===== end corpus: SzpiroConjectureSharp.lean =====

-- ===== bridge (hand-written, 0 sorry) =====
/-!
# Bridge I4: `SzpiroConjectureSharp.OverRationals` → `SzpiroConjecture.OverRationals`

The sharp rational statement is a 3-fold conjunction whose first conjunct is the plain
rational Szpiro bound. The only obstruction is that each file declares its own
`ConductorCount.KodairaSymbol` inductive, hence its own `IsTateForm`, `oggValues`,
`conductorExponent` and `conductor`. We build the explicit bijection between the two
`KodairaSymbol` types, show it preserves `IsTateForm` and `componentCount`, deduce that the
two `oggValues` sets are equal, hence the two `conductor` functions agree, and conclude.
`OverField` / `ConstantComputable` are NOT bridged (different constants `C`; out of scope).
-/

namespace IntraBridges.I4

abbrev KS := SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol
abbrev KT := SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol

/-- Explicit map between the two files' Kodaira symbol types. -/
def kmap : KS → KT
  | .typeI n => .typeI n
  | .typeII => .typeII
  | .typeIII => .typeIII
  | .typeIV => .typeIV
  | .typeIStar n => .typeIStar n
  | .typeIVStar => .typeIVStar
  | .typeIIIStar => .typeIIIStar
  | .typeIIStar => .typeIIStar

/-- Inverse map. -/
def kinv : KT → KS
  | .typeI n => .typeI n
  | .typeII => .typeII
  | .typeIII => .typeIII
  | .typeIV => .typeIV
  | .typeIStar n => .typeIStar n
  | .typeIVStar => .typeIVStar
  | .typeIIIStar => .typeIIIStar
  | .typeIIStar => .typeIIStar

theorem kmap_kinv (κ : KT) : kmap (kinv κ) = κ := by cases κ <;> rfl

theorem componentCount_kmap (κ : KS) :
    (kmap κ).componentCount = κ.componentCount := by cases κ <;> rfl

variable {p : ℕ} [Fact p.Prime]

theorem isTateForm_kmap (W : WeierstrassCurve ℤ_[p]) (κ : KS) :
    SzpiroConjectureSharp.Corollaries.ConductorCount.IsTateForm W (kmap κ) ↔
      SzpiroConjecture.Corollaries.ConductorCount.IsTateForm W κ := by
  rcases κ with n | _ | _ | _ | n | _ | _ | _
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · rcases n with _ | n
    · exact Iff.rfl
    · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl

theorem oggValues_eq (E : WeierstrassCurve ℚ_[p]) :
    SzpiroConjecture.Corollaries.ConductorCount.oggValues E =
      SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues E := by
  ext f
  constructor
  · rintro ⟨W, κ, hM, hT, hf⟩
    refine ⟨W, kmap κ, hM, (isTateForm_kmap W κ).2 hT, ?_⟩
    rw [componentCount_kmap]
    exact hf
  · rintro ⟨W, κ, hM, hT, hf⟩
    refine ⟨W, kinv κ, hM, ?_, ?_⟩
    · rw [← kmap_kinv κ] at hT
      exact (isTateForm_kmap W (kinv κ)).1 hT
    · rw [← componentCount_kmap, kmap_kinv]
      exact hf

theorem conductorExponent_eq (E : WeierstrassCurve ℚ_[p]) :
    SzpiroConjecture.Corollaries.ConductorCount.conductorExponent E =
      SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent E := by
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductorExponent
    SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent
  rw [oggValues_eq]

/-- The two files' conductors agree on every rational Weierstrass curve. -/
theorem conductor_eq (E : WeierstrassCurve ℚ) :
    SzpiroConjecture.Corollaries.ConductorCount.conductor E =
      SzpiroConjectureSharp.Corollaries.ConductorCount.conductor E := by
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductor
    SzpiroConjectureSharp.Corollaries.ConductorCount.conductor
  congr 1
  funext q
  rw [@conductorExponent_eq (q : ℕ) ⟨q.2⟩]

/-- I4 (main): sharp rational Szpiro ⇒ plain rational Szpiro. -/
theorem sharp_to_overRationals (h : SzpiroConjectureSharp.OverRationals) :
    SzpiroConjecture.OverRationals := by
  intro n W hΔ hW B hB
  have hW' : SzpiroConjectureSharp.Corollaries.IsGloballyMinimal W := hW
  have hB' : B = SzpiroConjectureSharp.Corollaries.sizeRoot (1 / ((n + 5 : ℕ) + 1))
      (SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant (n + 5))
      (SzpiroConjectureSharp.Corollaries.ConductorCount.conductor (W.baseChange ℚ)) := by
    rw [← conductor_eq]
    exact hB
  exact (h n W hΔ hW' B hB').1

/-- Corpus-level form. -/
theorem sharpStatement_to_overRationals (h : SzpiroConjectureSharp.Statement) :
    SzpiroConjecture.OverRationals :=
  sharp_to_overRationals h.2

end IntraBridges.I4

#print axioms IntraBridges.I4.isTateForm_kmap
#print axioms IntraBridges.I4.oggValues_eq
#print axioms IntraBridges.I4.conductor_eq
#print axioms IntraBridges.I4.sharp_to_overRationals
#print axioms IntraBridges.I4.sharpStatement_to_overRationals
