import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DedekindConjecture

open NumberField

def Quotient : Prop :=
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s

def Compositum : Prop :=
  ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s

def Statement : Prop := Quotient ∧ Compositum


end DedekindConjecture

/-! ## Verification of `Compositum` (line 15): positivity of its character (2026-12-08)
Definitions above are verbatim (only the final `theorem statement` line, an unproved placeholder,
was removed). `Compositum` asks that `ζ_{K⊔M} ζ_{K⊓M} / (ζ_K ζ_M)` be entire. In the Galois closure
with group `G`, `K ↔ H₁`, `M ↔ H₂`, `K⊔M ↔ H₁ ⊓ H₂`, `K⊓M ↔ H₁ ⊔ H₂`, this quotient is the Artin
L-function of `Ind_{H₁⊓H₂} 1 + Ind_{H₁⊔H₂} 1 - Ind_{H₁} 1 - Ind_{H₂} 1`. By Frobenius reciprocity
the multiplicity of an irreducible `V` is `dim V^{H₁⊓H₂} + dim V^{H₁⊔H₂} - dim V^{H₁} - dim V^{H₂}`.
Proved below, for any finite-dimensional representation over any field: this number is `≥ 0`.
So the character is effective (a true representation, trivial part `1 + 1 - 1 - 1 = 0`) and
`Compositum` follows from Artin's holomorphy conjecture: an open conjecture, not a false statement.
Frobenius reciprocity and the Galois/L-function dictionary are standard and not formalized here. -/

namespace DedekindConjecture.VerifyCompositum

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable (ρ : Representation k G V)

/-- Vectors fixed by every element of `H`. -/
def fixedSub (H : Subgroup G) : Submodule k V where
  carrier := {v | ∀ h ∈ H, ρ h v = v}
  add_mem' := by
    intro a b ha hb h hh
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha h hh, hb h hh]
  zero_mem' := by intro h _; simp
  smul_mem' := by
    intro c v hv h hh
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, hv h hh]

lemma mem_fixedSub {H : Subgroup G} {v : V} : v ∈ fixedSub ρ H ↔ ∀ h ∈ H, ρ h v = v := Iff.rfl

/-- Stabilizer of a vector. -/
def stab (v : V) : Subgroup G where
  carrier := {g | ρ g v = v}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    calc ρ a⁻¹ v = ρ a⁻¹ (ρ a v) := by rw [ha]
      _ = ρ (a⁻¹ * a) v := by rw [map_mul, Module.End.mul_apply]
      _ = v := by rw [inv_mul_cancel, map_one, Module.End.one_apply]

lemma fixedSub_sup (H₁ H₂ : Subgroup G) :
    fixedSub ρ (H₁ ⊔ H₂) = fixedSub ρ H₁ ⊓ fixedSub ρ H₂ := by
  ext v
  rw [Submodule.mem_inf, mem_fixedSub, mem_fixedSub, mem_fixedSub]
  constructor
  · intro hv
    exact ⟨fun h hh => hv h (le_sup_left (a := H₁) hh), fun h hh => hv h (le_sup_right (b := H₂) hh)⟩
  · rintro ⟨h₁, h₂⟩ h hh
    have hle : H₁ ⊔ H₂ ≤ stab ρ v := sup_le (fun g hg => h₁ g hg) (fun g hg => h₂ g hg)
    exact hle hh

lemma fixedSub_anti {H H' : Subgroup G} (hH : H ≤ H') : fixedSub ρ H' ≤ fixedSub ρ H :=
  fun _ hv h hh => hv h (hH hh)

/-- Positivity of the `Compositum` character on every finite-dimensional representation. -/
theorem compositum_multiplicity_nonneg [FiniteDimensional k V] (H₁ H₂ : Subgroup G) :
    Module.finrank k (fixedSub ρ H₁) + Module.finrank k (fixedSub ρ H₂) ≤
      Module.finrank k (fixedSub ρ (H₁ ⊓ H₂)) + Module.finrank k (fixedSub ρ (H₁ ⊔ H₂)) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, fixedSub_sup]
  have hle : fixedSub ρ H₁ ⊔ fixedSub ρ H₂ ≤ fixedSub ρ (H₁ ⊓ H₂) :=
    sup_le (fixedSub_anti ρ inf_le_left) (fixedSub_anti ρ inf_le_right)
  exact Nat.add_le_add_right (Submodule.finrank_mono hle) _

end DedekindConjecture.VerifyCompositum

#print axioms DedekindConjecture.VerifyCompositum.fixedSub_sup
#print axioms DedekindConjecture.VerifyCompositum.compositum_multiplicity_nonneg
