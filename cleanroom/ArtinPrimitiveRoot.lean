import Mathlib

/-!
# Clean-room twin: Artin's primitive root conjecture

Written blind under protocol USR-05, from the classical literature only:
* E. Artin (1927): conjecture; constant `A = ∏_p (1 - 1/(p(p-1))) ≈ 0.3739558136`.
* D. H. Lehmer, E. Lehmer (1957): numerical discrepancy; H. Heilbronn: correction factor.
* C. Hooley (1967): the density formula under GRH for the Kummer fields `ℚ(ζ_n, a^(1/n))`.
* R. Heath-Brown (1986): unconditionally, at most two primes `a` fail the qualitative form.

Two statements, deliberately separated:
1. `ArtinQualitative`: `a ≠ -1`, `a` not a square ⇒ infinitely many primes `p` with `a`
   a primitive root mod `p`.
2. `ArtinDensity`: density exactly `A` only when, in addition, `a` is not a perfect power
   and its squarefree part `a₁` satisfies `a₁ ≢ 1 (mod 4)`. Example: for `a = 5`
   (`a₁ = 5 ≡ 1`) Hooley's density is `A · 20/19 ≠ A`. "Non-square and `≠ -1` ⇒ density `A`"
   is FALSE as stated. `ArtinDensityHooley` gives the corrected value for `h = 1`.
The density forms are restricted to `a ≥ 2` (positive base; negative bases have extra
cases that we did not re-derive in the clean room).

GRH for Kummer fields is not in Mathlib: everything is stated unconditionally as conjectures.

Conventions avoided:
* `1 / (p * (p - 1))` is computed in `ℝ` (in `ℕ` it is `0`).
* No `∏'` (it returns `1` on non-multipliable families): the constant is the limit of
  finite partial products, via `Tendsto`.
* Counting via `Set.ncard` (no `DecidablePred` on `orderOf` needed).
* `orderOf (0 : ZMod p) = 0 ≠ p - 1` for `p ≥ 2`, so primes dividing `a` are excluded.
* `x / 0 = 0` in `ℝ`: the ratio at `x < 2` is junk, irrelevant for a limit `x → ∞`.
-/

set_option autoImplicit false

namespace CleanRoom.Artin

open Filter Topology

/-- `a` is a primitive root modulo `p`: the class of `a` in `ZMod p` has order `p - 1`. -/
def IsPrimRootMod (a : ℤ) (p : ℕ) : Prop := orderOf (a : ZMod p) = p - 1

/-- Primes for which `a` is a primitive root. -/
def artinPrimes (a : ℤ) : Set ℕ := {p | p.Prime ∧ IsPrimRootMod a p}

/-- `N_a(x) = #{p ≤ x prime : a primitive root mod p}`. -/
noncomputable def artinCount (a : ℤ) (x : ℕ) : ℕ :=
  {p : ℕ | p.Prime ∧ p ≤ x ∧ IsPrimRootMod a p}.ncard

/-- `π(x) = #{p ≤ x prime}`. -/
noncomputable def primeCount (x : ℕ) : ℕ := {p : ℕ | p.Prime ∧ p ≤ x}.ncard

/-- Partial Artin products `∏_{p ≤ N} (1 - 1/(p(p-1)))`, in `ℝ`. -/
noncomputable def artinPartial (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))

/-- `A` is Artin's constant: the limit of the partial products. -/
def IsArtinConstant (A : ℝ) : Prop := Tendsto artinPartial atTop (𝓝 A)

/-- `a = b ^ h` for some `b : ℤ` and `h ≥ 2`. -/
def IsPerfectPower (a : ℤ) : Prop := ∃ b : ℤ, ∃ h : ℕ, 2 ≤ h ∧ b ^ h = a

/-- `a₁` is the squarefree part of `a`: `a = a₁ m²` with `a₁` squarefree. -/
def IsSqfreePart (a a₁ : ℤ) : Prop := Squarefree a₁ ∧ ∃ m : ℤ, a = a₁ * m ^ 2

/-- **Artin's conjecture, qualitative form.** -/
def ArtinQualitative : Prop :=
  ∀ a : ℤ, a ≠ -1 → ¬ IsSquare a → (artinPrimes a).Infinite

/-- **Artin's conjecture, density form** (Hooley's theorem under GRH):
for `a ≥ 2` not a perfect power with squarefree part `≢ 1 (mod 4)`,
`N_a(x) / π(x) → A`. -/
def ArtinDensity : Prop :=
  ∃ A : ℝ, IsArtinConstant A ∧
    ∀ a : ℤ, 2 ≤ a → ¬ IsPerfectPower a →
      (∀ a₁ : ℤ, IsSqfreePart a a₁ → a₁ % 4 ≠ 1) →
        Tendsto (fun x : ℕ => (artinCount a x : ℝ) / (primeCount x : ℝ)) atTop (𝓝 A)

/-- **Hooley's corrected density, `h = 1`, `a ≥ 2`:** if `a₁ ≡ 1 (mod 4)` the density is
`A · (1 - μ(a₁) ∏_{q ∣ a₁} 1/(q² - q - 1))`, else `A`. For squarefree `a₁ > 0`,
`μ(a₁) = (-1)^ω(a₁)`. Check: `a = 5` gives `A · (1 + 1/19) = 20A/19`. -/
def ArtinDensityHooley : Prop :=
  ∃ A : ℝ, IsArtinConstant A ∧
    ∀ a : ℤ, 2 ≤ a → ¬ IsPerfectPower a → ∀ a₁ : ℤ, IsSqfreePart a a₁ →
      Tendsto (fun x : ℕ => (artinCount a x : ℝ) / (primeCount x : ℝ)) atTop
        (𝓝 (if a₁ % 4 = 1 then
              A * (1 - (-1 : ℝ) ^ a₁.natAbs.primeFactors.card *
                ∏ q ∈ a₁.natAbs.primeFactors, 1 / ((q : ℝ) ^ 2 - (q : ℝ) - 1))
            else A))

/-! ## Non-vacuity -/

/-- `2` is a primitive root mod `5`. -/
example : IsPrimRootMod 2 5 := by
  unfold IsPrimRootMod
  rw [show (5 : ℕ) - 1 = 4 from rfl, orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

/-- `-1` is excluded: it is a perfect power (`(-1)^3`), as are `0` and `1`. -/
example : IsPerfectPower (-1) := ⟨-1, 3, by norm_num, by norm_num⟩

end CleanRoom.Artin
