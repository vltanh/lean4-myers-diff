module

public import Myers.Matching
public import Mathlib.Algebra.BigOperators.Intervals

/-! At each corner an optimal path determines a row or column to remove. -/

@[expose] public section

namespace Myers
open Finset
noncomputable section
variable {α : Type} {A B : Word α} {n i j z d k : ℕ}

lemma peel_x (A B : Word α) (i j n : ℕ) :
    tri A B i j (n + 1) = tri A B (i + 1) j n +
      ∑ t ∈ range (n + 1), snake A B i (j + t) := by
  unfold tri
  rw [sum_range_succ' (fun d => layer A B i j d (d + 1)),
      sum_range_succ' (fun t => snake A B i (j + t))]
  have e : ∀ a, layer A B i j (a + 1) (a + 1 + 1) =
      layer A B (i + 1) j a (a + 1) + snake A B i (j + (a + 1)) := by
    intro a
    unfold layer
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.add_zero, Nat.sub_zero]
    congr 1
    apply sum_congr rfl
    intro t _
    rw [show i + (t + 1) = i + 1 + t by omega]
  simp_rw [e]
  rw [sum_add_distrib]
  simp [layer, add_assoc]

lemma peel_y (A B : Word α) (i j n : ℕ) :
    tri A B i j (n + 1) = tri A B i (j + 1) n +
      ∑ t ∈ range (n + 1), snake A B (i + t) j := by
  unfold tri
  rw [sum_range_succ' (fun d => layer A B i j d (d + 1)),
      sum_range_succ' (fun t => snake A B (i + t) j)]
  have e : ∀ a, layer A B i j (a + 1) (a + 1 + 1) =
      layer A B i (j + 1) a (a + 1) + snake A B (i + (a + 1)) j := by
    intro a
    unfold layer
    rw [sum_range_succ]
    simp only [Nat.sub_self, Nat.add_zero]
    congr 1
    apply sum_congr rfl
    intro t ht
    simp only [mem_range] at ht
    rw [show j + (a + 1 - t) = j + 1 + (a - t) by omega]
  simp_rw [e]
  rw [sum_add_distrib]
  simp [layer, add_assoc]

lemma tel (f u : ℕ → ℕ) (a : ∀ t, u t ≤ f t) (b : ∀ t, f t ≤ u (t + 1)) (n : ℕ) :
    (∑ t ∈ range (n + 1), (f t - u t)) + u 0 ≤ f n := by
  induction n with
  | zero => simp; have := a 0; omega
  | succ n ih =>
    rw [sum_range_succ]
    have := a (n + 1)
    have := b n
    omega

lemma next_side (Q : Path A B (L A B)) (h : F A B i j < L A B) :
    F A B i j + i < Q.x (F A B i j) ∨ F A B i j + j < Q.y (F A B i j) := by
  by_contra! g
  have := (Q.cut (Nat.succ_le_of_lt h)).leF (Q.budget h g.1 g.2)
  omega

lemma slice (Q : Path A B (L A B)) (hn : Narrow A (2 * D A B) z)
    (h : i + j + d = D A B) :
    F A B i (j + d) ≤ F A B i j + z ∨ F A B (i + d) j ≤ F A B i j + z := by
  by_cases g : F A B i j < L A B
  case neg => exact Or.inl ((fle A B i (j + d)).trans (by omega))
  have qb : Q.fits (D A B) (D A B) := by
    intro t ht
    obtain ⟨a, b⟩ := optimal_fits Q t ht
    unfold D; omega
  rcases next_side Q g with ex | ey
  · left
    obtain ⟨P, p⟩ := attain A B i (j + d)
    have u : F A B i j ≤ F A B i (j + d) := monoF le_rfl (by omega)
    refine compare_paths P Q u ?_ qb ?_ hn
    · intro t ht; obtain ⟨a, b⟩ := p t ht; omega
    intro r s _ hr gs hs eq hx
    have m := hs.trans_le P.opt
    have := shared P Q hr m hx eq
    have := advance Q.sx gs m
    have := (p r hr).1
    omega
  · right
    obtain ⟨P, p⟩ := attain A B (i + d) j
    have u : F A B i j ≤ F A B (i + d) j := monoF (by omega) le_rfl
    refine compare_paths P Q u ?_ qb ?_ hn
    · intro t ht; obtain ⟨a, b⟩ := p t ht; omega
    intro r s _ hr gs hs eq hx
    have m := hs.trans_le P.opt
    have := shared P Q hr m hx eq
    have := advance Q.sy gs m
    have := (p r hr).2
    omega

theorem triangle_bound (hn : Narrow A (2 * D A B) z) (h : i + j + d = D A B) :
    tri A B i j (d + 1) + U A B i j ≤ L A B + d * z := by
  induction d generalizing i j with
  | zero =>
    simp [tri, layer, snake]
    have := ule A B i j
    have := fle A B i j
    omega
  | succ d ih =>
    have Q : Path A B (L A B) := (attain A B A.len B.len).choose
    rw [Nat.succ_mul]
    rcases slice Q hn h with ex | ey
    · rw [peel_x]
      have t := tel (fun r => F A B i (j + r)) (fun r => U A B i (j + r))
        (fun r => ule A B i (j + r)) (fun r => uy A B i (j + r)) (d + 1)
      have := ih (i := i + 1) (j := j) (by omega)
      have := ux A B i j
      simp only [Nat.add_zero] at t
      unfold snake
      omega
    · rw [peel_y]
      have t := tel (fun r => F A B (i + r) j) (fun r => U A B (i + r) j)
        (fun r => ule A B (i + r) j) (fun r => ux A B (i + r) j) (d + 1)
      have := ih (i := i) (j := j + 1) (by omega)
      have := uy A B i j
      simp only [Nat.add_zero] at t
      unfold snake
      omega

lemma part_le (A B : Word α) (d i : ℕ) (h : i ≤ d) :
    layer A B 0 0 d (i + 1) ≤ layer A B 0 0 d (d + 1) := by
  exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h))

/-- **Theorem 5.1** (`thm:det`). An interval bound on the first word controls the actual search. -/
theorem search_bound (hn : Narrow A (2 * D A B) z) :
    successes A B ≤ L A B + D A B * z := by
  have h := triangle_bound hn (i := 0) (j := 0) (d := D A B) (by omega)
  have g := part_le A B (D A B) (del A B) (by unfold D; omega)
  unfold successes tri at *
  rw [sum_range_succ] at h
  omega

lemma trace_le (A B : Word α) (i j d : ℕ) (h : i + j = d) :
    F A B i j ≤ tri A B 0 0 d + layer A B 0 0 d (i + 1) := by
  have s : snake A B i j ≤ layer A B 0 0 d (i + 1) := by
    unfold layer
    rw [sum_range_succ]
    simp [show d - i=j by omega]
  suffices U A B i j ≤ tri A B 0 0 d by unfold snake at s; omega
  induction d generalizing i j with
  | zero =>
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp [U, tri]
  | succ d ih =>
    have low (x y : ℕ) (xy : x + y=d) : F A B x y ≤ tri A B 0 0 (d + 1) := by
      have t := ih x y xy (by
        unfold layer
        rw [sum_range_succ]
        simp [show d - x=y by omega])
      have w := part_le A B d x (by omega)
      have a : snake A B x y ≤ layer A B 0 0 d (x + 1) := by
        unfold layer
        rw [sum_range_succ]
        simp [show d - x=y by omega]
      unfold tri at *
      rw [sum_range_succ]
      unfold snake at a
      omega
    unfold U
    apply max_le
    · split
      · omega
      · exact low _ _ (by omega)
    · split
      · omega
      · exact low _ _ (by omega)

/-- **Lemma 3.1** (`lem:time`). The trace contains at least as many successes as an optimum. -/
lemma trace_lower (A B : Word α) : L A B ≤ successes A B := by
  have Q : Path A B (L A B) := (attain A B A.len B.len).choose
  exact (Q.leF (optimal_fits Q)).trans (trace_le A B _ _ (D A B) rfl)

/-- Every admissible interval has width at most H. -/
lemma narrow_H (A : Word α) (h : ℕ) : Narrow A h (H A h) := by
  apply Nat.sInf_mem (s := {z : ℕ | Narrow A h z})
  exact ⟨A.len, fun u w hw _ _ _ _ _ _ => by omega⟩

lemma transpose_snake (A B : Word α) (i j : ℕ) : snake A B i j = snake B A j i := by
  unfold snake U
  simp only [transpose_F A B, max_comm]

/-- Exchanging the inputs reverses each complete layer. -/
lemma transpose_tri (A B : Word α) (n : ℕ) : tri A B 0 0 n = tri B A 0 0 n := by
  apply sum_congr rfl
  intro d _
  unfold layer
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro t ht
  have := mem_range.mp ht
  rw [Nat.add_sub_cancel, show d - (d - t) = t by omega, transpose_snake]

lemma completed_bound (A B : Word α) :
    tri A B 0 0 (D A B + 1) ≤ L A B + D A B * H A (2 * D A B) := by
  exact (Nat.le_add_right _ _).trans
    (triangle_bound (narrow_H A _) (i := 0) (j := 0) (d := D A B) (by omega))

/-- **Theorem 5.1** (`thm:det`). The actual trace ends inside the last layer.
Completing it permits a bound from either input. -/
theorem deterministic (A B : Word α) :
    L A B ≤ successes A B ∧ successes A B ≤ tri A B 0 0 (D A B + 1) ∧
    tri A B 0 0 (D A B + 1) ≤ L A B + D A B * min (H A (2 * D A B)) (H B (2 * D A B)) := by
  refine ⟨trace_lower A B, ?_, ?_⟩
  · unfold successes tri
    rw [sum_range_succ]
    exact Nat.add_le_add_left (part_le A B _ _ (Nat.le_add_right _ _)) _
  · have l : L B A = L A B := transpose_F B A _ _
    have d : D B A = D A B := by unfold D del ins; rw [l, Nat.add_comm]
    rcases le_total (H A (2 * D A B)) (H B (2 * D A B)) with h | h
    · rw [min_eq_left h]
      exact completed_bound A B
    · rw [min_eq_right h, transpose_tri]
      simpa only [l, d] using completed_bound B A

end
end Myers
