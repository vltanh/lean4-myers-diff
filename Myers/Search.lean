import Myers.Matching

/-! A second proof of the path bound, by peeling a triangle at its corner.
We need no choice of tie-breaking rule for an optimal traceback. -/
namespace Myers
open Finset
noncomputable section
variable {α : Type} {A B : Word α} {n i j z d k : ℕ}

def layer (A B : Word α) (i j d a : ℕ) :=
  ∑ t ∈ range a, snake A B (i+t) (j+(d-t))

def tri (A B : Word α) (i j n : ℕ) :=
  ∑ d ∈ range n, layer A B i j d (d+1)

def successes (A B : Word α) :=
  tri A B 0 0 (D A B) + layer A B 0 0 (D A B) (del A B + 1)

def states (A B : Word α) :=
  D A B * (D A B + 1) / 2 + del A B + 1

/-- Unit cost per visited state and per successful comparison. -/
def work (A B : Word α) := states A B + successes A B

lemma peel_x (A B : Word α) (i j n : ℕ) :
    tri A B i j (n+1) = tri A B (i+1) j n +
      ∑ t ∈ range (n+1), snake A B i (j+t) := by
  unfold tri
  rw [sum_range_succ' (fun d => layer A B i j d (d+1)),
      sum_range_succ' (fun t => snake A B i (j+t))]
  have e : ∀ a, layer A B i j (a+1) (a+1+1) =
      layer A B (i+1) j a (a+1) + snake A B i (j+(a+1)) := by
    intro a
    unfold layer
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.add_zero, Nat.sub_zero]
    congr 1
    apply sum_congr rfl
    intro t _
    rw [show i+(t+1) = i+1+t by omega]
  simp_rw [e]
  rw [sum_add_distrib]
  simp [layer, add_assoc]

lemma peel_y (A B : Word α) (i j n : ℕ) :
    tri A B i j (n+1) = tri A B i (j+1) n +
      ∑ t ∈ range (n+1), snake A B (i+t) j := by
  unfold tri
  rw [sum_range_succ' (fun d => layer A B i j d (d+1)),
      sum_range_succ' (fun t => snake A B (i+t) j)]
  have e : ∀ a, layer A B i j (a+1) (a+1+1) =
      layer A B i (j+1) a (a+1) + snake A B (i+(a+1)) j := by
    intro a
    unfold layer
    rw [sum_range_succ]
    simp only [Nat.sub_self,Nat.add_zero]
    congr 1
    apply sum_congr rfl
    intro t ht
    simp only [mem_range] at ht
    rw [show j+(a+1-t) = j+1+(a-t) by omega]
  simp_rw [e]
  rw [sum_add_distrib]
  simp [layer, add_assoc]

lemma tel (f u : ℕ → ℕ) (a : ∀ t, u t ≤ f t) (b : ∀ t, f t ≤ u (t+1)) (n : ℕ) :
    (∑ t ∈ range (n+1), (f t - u t)) + u 0 ≤ f n := by
  induction n with
  | zero => simp; have := a 0; omega
  | succ n ih =>
    rw [sum_range_succ]
    have := a (n+1)
    have := b n
    omega

lemma next_side (Q : Path A B (L A B)) (h : F A B i j < L A B) :
    F A B i j + i < Q.x (F A B i j) ∨ F A B i j + j < Q.y (F A B i j) := by
  by_contra! g
  have := (Q.cut (Nat.succ_le_of_lt h)).leF (Q.budget h g.1 g.2)
  omega

lemma slice (Q : Path A B (L A B)) (hn : Narrow A (2*D A B) z)
    (h : i+j+d = D A B) :
    F A B i (j+d) ≤ F A B i j + z ∨ F A B (i+d) j ≤ F A B i j + z := by
  by_cases g : F A B i j < L A B
  case neg => exact Or.inl ((fle A B i (j+d)).trans (by omega))
  have qb : Q.fits (D A B) (D A B) := by
    intro t ht
    obtain ⟨a,b⟩ := optimal_fits Q t ht
    unfold D; omega
  rcases next_side Q g with ex | ey
  · left
    obtain ⟨P,p⟩ := attain A B i (j+d)
    have u : F A B i j ≤ F A B i (j+d) := monoF le_rfl (by omega)
    refine compare_paths P Q u ?_ qb ?_ hn
    · intro t ht; obtain ⟨a,b⟩ := p t ht; omega
    intro r s _ hr gs hs eq hx
    have m := hs.trans_le P.opt
    have := shared P Q hr m hx eq
    have := advance Q.sx gs m
    have := (p r hr).1
    omega
  · right
    obtain ⟨P,p⟩ := attain A B (i+d) j
    have u : F A B i j ≤ F A B (i+d) j := monoF (by omega) le_rfl
    refine compare_paths P Q u ?_ qb ?_ hn
    · intro t ht; obtain ⟨a,b⟩ := p t ht; omega
    intro r s _ hr gs hs eq hx
    have m := hs.trans_le P.opt
    have := shared P Q hr m hx eq
    have := advance Q.sy gs m
    have := (p r hr).2
    omega

theorem triangle_bound (hn : Narrow A (2*D A B) z) (h : i+j+d = D A B) :
    tri A B i j (d+1) + U A B i j ≤ L A B + d*z := by
  induction d generalizing i j with
  | zero =>
    simp [tri,layer,snake]
    have := ule A B i j
    have := fle A B i j
    omega
  | succ d ih =>
    have Q : Path A B (L A B) := (attain A B A.len B.len).choose
    rw [Nat.succ_mul]
    rcases slice Q hn h with ex | ey
    · rw [peel_x]
      have t := tel (fun r => F A B i (j+r)) (fun r => U A B i (j+r))
        (fun r => ule A B i (j+r)) (fun r => uy A B i (j+r)) (d+1)
      have := ih (i:=i+1) (j:=j) (by omega)
      have := ux A B i j
      simp only [Nat.add_zero] at t
      unfold snake
      omega
    · rw [peel_y]
      have t := tel (fun r => F A B (i+r) j) (fun r => U A B (i+r) j)
        (fun r => ule A B (i+r) j) (fun r => ux A B (i+r) j) (d+1)
      have := ih (i:=i) (j:=j+1) (by omega)
      have := uy A B i j
      simp only [Nat.add_zero] at t
      unfold snake
      omega

lemma part_le (A B : Word α) (d i : ℕ) (h : i ≤ d) :
    layer A B 0 0 d (i+1) ≤ layer A B 0 0 d (d+1) := by
  exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h))

theorem search_bound (hn : Narrow A (2*D A B) z) :
    successes A B ≤ L A B + D A B * z := by
  have h := triangle_bound hn (i:=0) (j:=0) (d:=D A B) (by omega)
  have g := part_le A B (D A B) (del A B) (by unfold D; omega)
  unfold successes tri at *
  rw [sum_range_succ] at h
  omega

lemma trace_le (A B : Word α) (i j d : ℕ) (h : i+j = d) :
    F A B i j ≤ tri A B 0 0 d + layer A B 0 0 d (i+1) := by
  have s : snake A B i j ≤ layer A B 0 0 d (i+1) := by
    unfold layer
    rw [sum_range_succ]
    simp [show d-i=j by omega]
  suffices U A B i j ≤ tri A B 0 0 d by unfold snake at s; omega
  induction d generalizing i j with
  | zero =>
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 0 := by omega
    simp [U,tri]
  | succ d ih =>
    have low (x y : ℕ) (xy : x+y=d) : F A B x y ≤ tri A B 0 0 (d+1) := by
      have t := ih x y xy (by
        unfold layer
        rw [sum_range_succ]
        simp [show d-x=y by omega])
      have w := part_le A B d x (by omega)
      have a : snake A B x y ≤ layer A B 0 0 d (x+1) := by
        unfold layer
        rw [sum_range_succ]
        simp [show d-x=y by omega]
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

lemma trace_lower (A B : Word α) : L A B ≤ successes A B := by
  have Q : Path A B (L A B) := (attain A B A.len B.len).choose
  exact (Q.leF (optimal_fits Q)).trans (trace_le A B _ _ (D A B) rfl)

end
end Myers
