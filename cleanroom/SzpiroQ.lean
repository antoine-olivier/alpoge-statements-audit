import Mathlib

/-!
# Clean-room twin: Szpiro's conjecture for elliptic curves over ℚ

Written blind under protocol USR-05, from the classical literature only:
* L. Szpiro (1983): `|Δ_min(E)| ≤ K(ε) · N(E)^(6+ε)`.
* J. Oesterlé (1988), D. W. Masser: modified Szpiro, equivalent to abc.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, VII.1 (minimal models) and
  Prop. VII.5.1 (reduction types).

Scope choice. Mathlib has integral Weierstrass models and their invariants `Δ`, `c₄`, `c₆`
but (to our knowledge) no conductor. We therefore state the conjecture exactly on the class
where the conductor is elementary: **semistable** integral models, i.e. `p ∣ Δ → p ∤ c₄`.
For such a model:
* it is minimal at every prime (a change of variables with `v_p(u) > 0` would make
  `c₄' = u⁻⁴ c₄` non-integral since `v_p(c₄) = 0`);
* reduction at every `p ∣ Δ` is multiplicative (Silverman VII.5.1);
* hence `Δ = ±Δ_min` and the conductor is `N = rad |Δ|`.
The general (additive reduction) form needs the conductor exponents (Ogg's formula) and is
left out; it implies the semistable form stated here.

Traps avoided:
* `[W.IsElliptic]` over `ℤ` means `IsUnit W.Δ`, i.e. `Δ = ±1`: no curve over ℚ has such a
  model (Tate), so the statement would be vacuous. We use `W.Δ ≠ 0` instead.
* `rad 0 = 1` by the `Nat.primeFactors` convention; excluded by `W.Δ ≠ 0`.
-/

set_option autoImplicit false

namespace CleanRoom.Szpiro

/-- Radical of a natural number (`rad 0 = 1` by Mathlib convention). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Semistable integral Weierstrass model over ℤ: nonzero discriminant and
`p ∣ Δ → p ∤ c₄` for every prime `p`. Such a model is globally minimal with conductor
`rad |Δ|` (see the module docstring). -/
def IsSemistableIntegralModel (W : WeierstrassCurve ℤ) : Prop :=
  W.Δ ≠ 0 ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄

/-- Conductor of a semistable integral model: `N = rad |Δ|`. -/
def conductorSemistable (W : WeierstrassCurve ℤ) : ℕ := rad W.Δ.natAbs

/-- Szpiro's conjecture, semistable form:
for every `ε > 0` there is `K(ε) > 0` with `|Δ_min| ≤ K(ε) · N^(6+ε)`. -/
def SzpiroSemistable : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ W : WeierstrassCurve ℤ, IsSemistableIntegralModel W →
      (W.Δ.natAbs : ℝ) ≤ K * (conductorSemistable W : ℝ) ^ (6 + ε)

/-- Modified Szpiro (Oesterlé–Masser), semistable form:
`max(|c₄|³, c₆²) ≤ K(ε) · N^(6+ε)`. The general form is equivalent to abc. -/
def SzpiroModifiedSemistable : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ W : WeierstrassCurve ℤ, IsSemistableIntegralModel W →
      max ((W.c₄.natAbs : ℝ) ^ 3) ((W.c₆.natAbs : ℝ) ^ 2) ≤
        K * (conductorSemistable W : ℝ) ^ (6 + ε)

/-! ## Non-vacuity: the curve 11a1, `y² + y = x³ - x² - 10x - 20` -/

/-- Cremona 11a1: `[a₁, a₂, a₃, a₄, a₆] = [0, -1, 1, -10, -20]`. -/
def E11a1 : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

theorem E11a1_Δ : E11a1.Δ = -161051 := by
  simp [E11a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem E11a1_c₄ : E11a1.c₄ = 496 := by
  simp [E11a1, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

/-- 11a1 satisfies the semistability hypothesis (`Δ = -11⁵`, `c₄ = 2⁴ · 31`). -/
theorem E11a1_semistable : IsSemistableIntegralModel E11a1 := by
  refine ⟨by rw [E11a1_Δ]; norm_num, fun p hp hpd => ?_⟩
  rw [E11a1_Δ] at hpd
  have h1 : p ∣ 11 ^ 5 := by
    have := Int.natAbs_dvd_natAbs.mpr hpd
    norm_num at this ⊢
    exact this
  have h11 : p = 11 :=
    (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h1)
  subst h11
  rw [E11a1_c₄]
  norm_num

end CleanRoom.Szpiro
