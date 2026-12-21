module

public import Myers

/-! Proofs for the unpruned insertion and deletion search. -/

@[expose] public section

namespace MyersChallenge
open Finset Real Myers Myers.Columns Myers.Conditioned
variable {α Ω : Type}

theorem greedy (a b : Word α) (i j : ℕ) :
    U a b i j ≤ F a b i j ∧
    (∀ r, U a b i j ≤ r → r < F a b i j → Hit a b (r + i) (r + j)) ∧
    ¬ Hit a b (F a b i j + i) (F a b i j + j) := by
  exact ⟨ule a b i j, fun _ => greedy_hit, greedy_end a b i j⟩

theorem stopping (a b : Word α) (i j : ℕ) :
    (a.len ≤ i + F a b i j ∧ b.len ≤ j + F a b i j ↔ del a b ≤ i ∧ ins a b ≤ j) ∧
    2 * L a b + D a b = a.len + b.len ∧
    states a b = (∑ d ∈ range (D a b), (d + 1)) + (del a b + 1) := by
  refine ⟨stop a b i j, ?_, state_count a b⟩
  have := llen a b
  unfold D del ins
  omega

theorem uniqueComparison (a b : Word α) (i j r i' j' r' : ℕ)
    (lo : U a b i j ≤ r) (hi : r < F a b i j)
    (lo' : U a b i' j' ≤ r') (hi' : r' < F a b i' j')
    (x : r + i = r' + i') (y : r + j = r' + j') :
    i = i' ∧ j = j' ∧ r = r' := by
  exact unique_hit lo hi lo' hi' x y

theorem unaryWork (n m : ℕ) :
    let d := (n - m) + (m - n)
    D (unary n) (unary m) = d ∧ successes (unary n) (unary m) = min n m ∧
    work (unary n) (unary m) = d * (d + 1) / 2 + (n - m) + 1 + min n m := by
  exact unary_work n m

theorem triangle (a b : Word α) :
    L a b ≤ successes a b ∧ successes a b ≤ tri a b 0 0 (D a b + 1) ∧
    tri a b 0 0 (D a b + 1) ≤ L a b + D a b * min (H a (2 * D a b)) (H b (2 * D a b)) := by
  exact deterministic a b

theorem simultaneous (μ : Law Ω) (A : Ω → Word α) (N : ℕ) (p t : ℝ)
    (cap : AtomCap μ A N p) (hp : 0 ≤ p) (lt : p < 1)
    (len : ∀ x, (A x).len = N) (ht : 0 ≤ t) :
    μ.pr (fun x => ∃ b : Word α, (L (A x) b : ℝ) + D (A x) b *
      ((t + 4 * gapCost p * D (A x) b) / decay p) < successes (A x) b) ≤
      (N + 1 : ℝ)^2 * exp (-t) := by
  exact one_random_input cap hp lt len t ht

theorem highProbability (μ : Law Ω) (A : Ω → Word α) (N : ℕ) (p k : ℝ)
    (cap : AtomCap μ A N p) (hp : 0 ≤ p) (lt : p < 1)
    (len : ∀ x, (A x).len = N) (hk : 0 ≤ k) :
    μ.pr (fun x => ∃ b : Word α, (L (A x) b : ℝ) + D (A x) b *
      (((k + 2) * log (N + 2) + 4 * gapCost p * D (A x) b) / decay p) <
      successes (A x) b) ≤ 1 / (N + 2 : ℝ)^k := by
  exact high_probability cap hp lt len k hk

theorem expectedWork (μ : Law Ω) (A B : Ω → Word α) (N M : ℕ) (p : ℝ)
    (cap : AtomCap μ A N p) (hp : 0 ≤ p) (lt : p < 1)
    (n : ∀ x, (A x).len = N) (m : ∀ x, (B x).len = M) :
    let h := 1 + (N : ℝ) + M + secondMoment μ A B
    h ≤ 4 * meanWork μ A B ∧
    meanWork μ A B ≤ (6 + (130 + 4 * gapCost p) / decay p + 1) * h := by
  exact strengthened cap hp lt n m

theorem productWork [Fintype α] [Inhabited α] (w : Weights α) (p : ℝ)
    (hp : 0 ≤ p) (lt : p < 1) (cap : ∀ x, w.q x ≤ p) (n m : ℕ)
    (B : (Fin n → α) → Word α) (len : ∀ x, (B x).len = m) :
    let μ := iid w (Fin n)
    let A := word (n := n) id (default : α)
    let h := 1 + (n : ℝ) + m + secondMoment μ A B
    h ≤ 4 * meanWork μ A B ∧
    meanWork μ A B ≤ (6 + (130 + 4 * gapCost p) / decay p + 1) * h := by
  exact product_bound w hp lt cap n m B len

theorem moments (m : ℕ) (hm : 0 < m) :
    ∃ (μ : Law (Fin m × (Fin (m^2) → Bool))) (A B : (Fin m × (Fin (m^2) → Bool)) → Word (Option Bool)),
      AtomCap μ A (m^2) (1 / 2) ∧ (∀ x, (A x).len = m^2 ∧ (B x).len = m^2) ∧
      μ.avg (fun x => (D (A x) (B x) : ℝ)) = 2 * m ∧
      secondMoment μ A B = 4 * (m : ℝ)^3 ∧ (m : ℝ)^3 ≤ meanWork μ A B := by
  exact ⟨Mixture.law _ hm, Mixture.first, Mixture.second hm, Mixture.separation m hm⟩

theorem visited (a b : Word Bool) (i j : ℕ) :
    (2 ≤ a.len → 1 < D a (dropTwo a i j)) ∧
    (a.len = b.len + 3 → 2 < D a b) := by
  exact example_layers a b i j

theorem biasedExcess (n : ℕ) (hn : 256 ≤ n) :
    let p := collision bias
    p / (1 - p) = 5 / 3 ∧ (17489 : ℝ) / 10000 < biasedMean (iid bias (Fin n)) (word id false) n := by
  exact ⟨by norm_num [collision, bias, bitWeight, Fintype.sum_bool], actual_biased n hn⟩

theorem fairDeficit (n : ℕ) (hn : 2 ≤ n) :
    let p := collision fair
    p / (1 - p) = 1 ∧ (iid fair (Fin (n + 3) ⊕ Fin n)).avg (fun x =>
      (snake (word Sum.inl false x) (word Sum.inr false x) 1 1 : ℝ)) ≤ 7 / 8 := by
  exact ⟨by norm_num [collision, fair], actual_fair n hn⟩

theorem conditionedRatio (k n : ℕ) (hk : 2 ≤ k) (hn : 3 ≤ n) :
    let w := heavy k
    let p := collision w
    0 < (iid w (Ix n)).pr full ∧ 0 < p ∧ p < 1 ∧
      ((k : ℝ) + 2) * (3 * p / (1 - p)) ≤ 324 * meanExcess w n := by
  exact Conditioned.unbounded k n hk hn

end MyersChallenge
