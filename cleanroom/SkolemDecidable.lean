import Mathlib

/-!
# Clean-room twin: the Skolem problem and its computable decidability

Written blind under protocol USR-05, from the classical literature only:
* Skolem (1934), Mahler (1935), Lech (1953): the zero set of a linear recurrence is a
  finite set plus finitely many arithmetic progressions. Ineffective.
* Skolem problem: given an integer linear recurrence, decide whether it has a zero. Open.
* Order `≤ 4`: decidable (Mignotte–Shorey–Tijdeman 1984; Vereshchagin 1985). Theorem.

The decidability trap (USR-01). In classical Lean every predicate has a `Decidable`
instance via `Classical.dec` (see `classical_decidable_is_free`), so `DecidablePred` says
nothing. We use `ComputablePred` (Mathlib `Computability.Halting`): the Boolean function
`fun r => decide (HasZero r)` must be partial recursive on the `Primcodable` type
`List ℤ × List ℤ`. Equivalently, a total `Computable` decider `Recurrence → Bool`.

Encoding. `r = (cs, init)` with `cs = [a₀, …, a_{k-1}]`, `init = [u 0, …, u (k-1)]`,
`u (n + k) = a₀ u n + a₁ u (n+1) + … + a_{k-1} u (n+k-1)`.
The state is the window `[u n, …, u (n+k-1)]`; `u n` is its head.
Mismatched lengths are still linear recurrences (`List.zipWith` truncates), so the
predicate is meaningful on every input; `WellFormed` is a computable side condition.
The empty recurrence gives `u n = 0` (`List.headD [] 0`), i.e. the zero sequence.
-/

set_option autoImplicit false

namespace CleanRoom.Skolem

/-- Integer linear recurrence: (coefficients, initial values). -/
abbrev Recurrence := List ℤ × List ℤ

/-- Coefficients and initial values have the same length (the order). -/
def WellFormed (r : Recurrence) : Prop := r.1.length = r.2.length

/-- Order of the recurrence. -/
def order (r : Recurrence) : ℕ := r.1.length

/-- One step of the window `[u n, …, u (n+k-1)] ↦ [u (n+1), …, u (n+k)]`. -/
def step (cs w : List ℤ) : List ℤ := w.tail ++ [(List.zipWith (· * ·) cs w).sum]

/-- The `n`-th term `u n`. -/
def term (r : Recurrence) (n : ℕ) : ℤ := ((step r.1)^[n] r.2).headD 0

/-- The Skolem predicate: the sequence has a zero. -/
def HasZero (r : Recurrence) : Prop := ∃ n : ℕ, term r n = 0

/-- The trap, proved: a `DecidablePred` instance exists for free in classical Lean. -/
theorem classical_decidable_is_free : Nonempty (DecidablePred HasZero) :=
  ⟨Classical.decPred _⟩

/-- **Skolem problem, decidable (OPEN):** the predicate is computable. -/
def SkolemComputable : Prop := ComputablePred HasZero

/-- Same, as an explicit total computable decider, correct on well-formed inputs. -/
def SkolemDecider : Prop :=
  ∃ f : Recurrence → Bool, Computable f ∧
    ∀ r : Recurrence, WellFormed r → (f r = true ↔ HasZero r)

/-- Decider restricted to orders `≤ k`. For `k = 4` this is a THEOREM
(Mignotte–Shorey–Tijdeman 1984, Vereshchagin 1985); for `k ≥ 5` it is open. -/
def SkolemDeciderOrderLE (k : ℕ) : Prop :=
  ∃ f : Recurrence → Bool, Computable f ∧
    ∀ r : Recurrence, WellFormed r → order r ≤ k → (f r = true ↔ HasZero r)

/-- The order-`≤ 4` theorem, as a named statement. -/
def SkolemOrderLE4 : Prop := SkolemDeciderOrderLE 4

/-- Sanity: a full decider gives every bounded-order decider. -/
theorem SkolemDecider.orderLE {k : ℕ} (h : SkolemDecider) : SkolemDeciderOrderLE k := by
  obtain ⟨f, hf, hc⟩ := h
  exact ⟨f, hf, fun r hr _ => hc r hr⟩

/-! ## Non-vacuity -/

/-- Fibonacci: `u 10 = 55`. -/
example : term ([1, 1], [0, 1]) 10 = 55 := by decide

/-- Fibonacci has a zero at `n = 0`. -/
example : HasZero ([1, 1], [0, 1]) := ⟨0, by decide⟩

/-- `u (n+1) = 2 u n`, `u 0 = 1`: closed form `u n = 2 ^ n`. -/
theorem iterate_double (n : ℕ) : (step [2])^[n] [1] = [2 ^ n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [step, pow_succ, mul_comm]

/-- The doubling sequence never vanishes: `HasZero` is not trivially true. -/
example : ¬ HasZero ([2], [1]) := by
  rintro ⟨n, hn⟩
  simp [term, iterate_double] at hn

end CleanRoom.Skolem
