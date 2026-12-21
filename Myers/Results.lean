module

public import Myers.Conditional
public import Myers.Mixture
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Interpretations of the counting and probability results. -/

@[expose] public section

namespace Myers
open Finset Real Columns
noncomputable section
variable {Ω α : Type}

lemma earlier_layers (n : ℕ) :
    2 * (∑ i ∈ range n, (i + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; nlinarith

/-- **Lemma 3.1** (`lem:time`). The last layer includes the state with deletion count del. -/
theorem state_count (a b : Word α) :
    states a b = (∑ d ∈ range (D a b), (d + 1)) + (del a b + 1) := by
  unfold states
  rw [← earlier_layers]
  omega

theorem unary_quadratic (n : ℕ) : n^2 ≤ 2 * work (unary n) (unary (2 * n)) := by
  have h : n * (n + 1) ≤ 2 * (n * (n + 1) / 2) + 1 := by omega
  unfold work
  rw [(unary_count n).2]
  nlinarith

/-- The two counterexample states are strictly before the stopping layer,
regardless of letters, so the loops cannot skip their extensions. -/
theorem example_layers (a b : Word Bool) (i j : ℕ) :
    (2 ≤ a.len → 1 < D a (dropTwo a i j)) ∧
    (a.len = b.len + 3 → 2 < D a b) := by
  have e : (dropTwo a i j).len = a.len - 2 := rfl
  have := llen a (dropTwo a i j)
  have := llen a b
  unfold D del ins
  omega

theorem excess_over_geometric (n : ℕ) (hn : 256 ≤ n) :
    collision bias / (1 - collision bias) < biasedMean (iid bias (Fin n)) (word id false) n := by
  refine lt_trans ?_ (actual_biased n hn)
  norm_num [collision, bias, bitWeight, Fintype.sum_bool]

theorem deficit_from_geometric (n : ℕ) (hn : 2 ≤ n) :
    (iid fair (Fin (n + 3) ⊕ Fin n)).avg (fun x =>
      (snake (word Sum.inl false x) (word Sum.inr false x) 1 1 : ℝ)) <
      collision fair / (1 - collision fair) := by
  apply lt_of_le_of_lt (actual_fair n hn)
  norm_num [collision, fair]

/-- **Theorem 1.1** (`thm:main`). Polynomial confidence for the simultaneous success bound. -/
theorem high_probability {μ : Law Ω} {A : Ω → Word α} {p : ℝ} {N : ℕ}
    (cap : AtomCap μ A N p) (hp : 0 ≤ p) (lt : p < 1)
    (n : ∀ x, (A x).len = N) (k : ℝ) (hk : 0 ≤ k) :
    μ.pr (fun x => ∃ b : Word α,
      (L (A x) b : ℝ) + D (A x) b *
        (((k + 2 : ℝ) * log (N + 2) + 4 * (rate hp lt).r * D (A x) b) / (rate hp lt).c) <
      successes (A x) b) ≤ 1 / (N + 2 : ℝ)^k := by
  apply le_trans (one_random_input cap hp lt n _ (mul_nonneg (by positivity)
    (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]))))
  have u : 0 < (N : ℝ) + 2 := by positivity
  have e : exp ((k + 2 : ℝ) * log (N + 2)) = (N + 2 : ℝ)^k * (N + 2 : ℝ)^2 := by
    rw [Real.rpow_def_of_pos u, add_mul, exp_add, mul_comm k]
    congr 1
    rw [show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num, exp_natCast_mul, exp_log (by positivity)]
  rw [exp_neg, e, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul, mul_comm]
  gcongr
  linarith

end
end Myers
