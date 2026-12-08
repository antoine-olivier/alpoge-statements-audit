import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRationals

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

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

def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

def Statement : Prop :=
  AbcStatement.AbcInequality

theorem statement : Statement := sorry

end AbcInequalityRationals

/-! # CLD-05 mutants of `AbcInequalityRationals.AbcStatement.NaturalInequalityAt`

M1 (coprimality removed): false for every `K` and every `ε ≤ 1`, in particular for the
exact constants `tower 3 (12 n + 90)` of the statement. Witness `2^m + 2^m = 2^(m+1)`.

M2 (ε = 0, coprimality kept): false for every `K`. Witness
`1 + (3^(2^(m+1)) - 1) = 3^(2^(m+1))`, using `2^(m+3) ∣ 3^(2^(m+1)) - 1`.

Both refutations show that the hypotheses `a.Coprime b` and `ε > 0` of the original are
load-bearing: removing either one makes the statement false. -/

namespace Mutant.Abc

open AbcInequalityRationals.AbcStatement

theorem naturalRadical_le_of_subset {x y : ℕ} (hy : y ≠ 0)
    (hsub : x.primeFactors ⊆ y.primeFactors) : naturalRadical x ≤ y := by
  unfold naturalRadical
  calc ∏ p ∈ x.primeFactors, p ≤ ∏ p ∈ y.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub
          (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    _ ≤ y := Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.prod_primeFactors_dvd y)

/-- Mutant M1: coprimality removed. -/
def NoCoprimeAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

theorem not_noCoprimeAt (ε K : ℝ) (hε : ε ≤ 1) : ¬ NoCoprimeAt ε K := by
  intro h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (4 * |K|) (by norm_num : (1 : ℝ) < 2)
  have key := h (2 ^ m) (2 ^ m) (2 ^ (m + 1)) (by positivity) (by positivity) (by ring)
  have hrad : naturalRadical (2 ^ m * 2 ^ m * 2 ^ (m + 1)) = 2 := by
    have : 2 ^ m * 2 ^ m * 2 ^ (m + 1) = 2 ^ (3 * m + 1) := by ring
    rw [this]
    unfold naturalRadical
    rw [Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    simp
  rw [hrad] at key
  push_cast at key
  have h4 : (2 : ℝ) ^ (1 + ε) ≤ 4 := by
    calc (2 : ℝ) ^ (1 + ε) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 + ε) := by positivity
  have hK : K * (2 : ℝ) ^ (1 + ε) ≤ |K| * 4 := by
    calc K * (2 : ℝ) ^ (1 + ε) ≤ |K| * (2 : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) hpos.le
      _ ≤ |K| * 4 := mul_le_mul_of_nonneg_left h4 (abs_nonneg K)
  have : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  nlinarith [abs_nonneg K, pow_pos (by norm_num : (0 : ℝ) < 2) m]

/-- M1 applied to the exact constants of the statement. -/
theorem not_noCoprime_statement_constants (n : ℕ) :
    ¬ NoCoprimeAt (1 / ((n : ℝ) + 1)) ((tower 3 (12 * n + 90) : ℕ) : ℝ) := by
  generalize ((tower 3 (12 * n + 90) : ℕ) : ℝ) = K
  apply not_noCoprimeAt
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- `2^(m+3) ∣ 3^(2^(m+1)) - 1` for every `m`. -/
theorem two_pow_dvd (m : ℕ) : 2 ^ (m + 3) ∣ 3 ^ (2 ^ (m + 1)) - 1 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hsplit : 3 ^ (2 ^ (k + 2)) - 1 = (3 ^ (2 ^ (k + 1)) - 1) * (3 ^ (2 ^ (k + 1)) + 1) := by
      have h1 : 1 ≤ 3 ^ (2 ^ (k + 1)) := Nat.one_le_pow _ _ (by norm_num)
      have : 3 ^ (2 ^ (k + 2)) = 3 ^ (2 ^ (k + 1)) * 3 ^ (2 ^ (k + 1)) := by
        rw [← pow_add]; congr 1; ring
      rw [this]
      zify [h1, Nat.one_le_pow _ _ (by norm_num : 0 < 3) |>.trans (le_refl _),
        (Nat.one_le_pow _ _ (by norm_num : 0 < 3)).trans (Nat.le_mul_of_pos_right _ (by positivity))]
      ring
    have h2 : 2 ∣ 3 ^ (2 ^ (k + 1)) + 1 := by
      have : Odd (3 ^ (2 ^ (k + 1))) := Odd.pow (by decide)
      obtain ⟨r, hr⟩ := this
      exact ⟨r + 1, by omega⟩
    rw [hsplit, pow_succ]
    exact Nat.mul_dvd_mul ih h2

/-- Mutant M2: ε = 0 (coprimality kept) is false for every constant `K`. -/
theorem not_epsilon_zero (K : ℝ) : ¬ NaturalInequalityAt 0 K := by
  intro h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (6 * |K|) (by norm_num : (1 : ℝ) < 2)
  set c := 3 ^ (2 ^ (m + 1)) with hc
  have hc1 : 2 ≤ c := by
    have : 3 ≤ c := by
      rw [hc]; calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (2 ^ (m + 1)) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
    omega
  obtain ⟨q, hq⟩ := two_pow_dvd m
  rw [← hc] at hq
  have hb : 0 < c - 1 := by omega
  have hcop : Nat.Coprime 1 (c - 1) := Nat.coprime_one_left _
  have key := h 1 (c - 1) c one_pos hb hcop (by omega)
  have hq0 : q ≠ 0 := by rintro rfl; omega
  -- rad(1 * (c-1) * c) ≤ 6 q
  have hsub : (1 * (c - 1) * c).primeFactors ⊆ (6 * q).primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, by positivity⟩
    rw [one_mul, hq] at hdvd
    rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hpp).mp h1 with h2 | h2
      · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h2)
        subst this; exact Dvd.dvd.mul_right (by norm_num) _
      · exact Dvd.dvd.mul_left h2 _
    · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow h1)
      subst this; exact Dvd.dvd.mul_right (by norm_num) _
  have hrad := naturalRadical_le_of_subset (by positivity) hsub
  have hradR : (naturalRadical (1 * (c - 1) * c) : ℝ) ≤ 6 * q := by exact_mod_cast hrad
  simp only [add_zero, Real.rpow_one] at key
  -- c - 1 = 2^(m+3) q, so q < c / 2^(m+3)
  have hqc : ((2 : ℝ) ^ (m + 3)) * q < c := by
    have : (c : ℝ) - 1 = (2 : ℝ) ^ (m + 3) * q := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hq
      push_cast [Nat.cast_sub (by omega : 1 ≤ c)] at this
      exact this
    linarith
  have hKc : (c : ℝ) ≤ |K| * (6 * q) := by
    calc (c : ℝ) ≤ K * (naturalRadical (1 * (c - 1) * c) : ℝ) := key
      _ ≤ |K| * (naturalRadical (1 * (c - 1) * c) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (Nat.cast_nonneg _)
      _ ≤ |K| * (6 * q) := mul_le_mul_of_nonneg_left hradR (abs_nonneg K)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have h8 : (2 : ℝ) ^ (m + 3) = 8 * 2 ^ m := by ring
  nlinarith [abs_nonneg K, pow_pos (by norm_num : (0 : ℝ) < 2) m]

end Mutant.Abc

#print axioms Mutant.Abc.not_noCoprimeAt
#print axioms Mutant.Abc.not_noCoprime_statement_constants
#print axioms Mutant.Abc.not_epsilon_zero
