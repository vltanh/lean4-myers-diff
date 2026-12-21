module

public import Myers.Fair

@[expose] public section

namespace Myers
open Finset
noncomputable section
variable {Ω : Type} {μ : Law Ω} {A B : Ω → Word Bool} {n m : ℕ}

lemma miss (fair : Fresh μ A B n)
    (i j : ℕ) (hi : i < n) (E : Ω → Prop)
    (past : ∀ x y, (A x).get = (A y).get → (∀ t, t < i → (B x).get t = (B y).get t) →
      E x → E y) :
    μ.pr (fun x => E x ∧ (B x).get i ≠ (A x).get j) = μ.pr E / 2 := by
  let f := fun x => (B x).get i = (A x).get j
  have e := μ.disjoint_add (fun x => E x ∧ f x) (fun x => E x ∧ ¬f x) (fun _ a b => b.2 a.2)
  have g : (fun x => (E x ∧ f x) ∨ E x ∧ ¬f x) = E := by
    funext x; apply propext; tauto
  rw [g] at e
  unfold f at e
  rw [fair i j hi E past] at e
  unfold Ne; linarith

lemma tie_mass (fair : Fresh μ A B n) (rev : Fresh μ B A m)
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    1 / 8 ≤ μ.pr (fun x => F (A x) (B x) 1 0 = F (A x) (B x) 0 1) := by
  let E := fun x => True ∧ (B x).get 0 ≠ (A x).get 0
  let G := fun x => E x ∧ (B x).get 1 ≠ (A x).get 0
  let H := fun x => G x ∧ (A x).get 1 ≠ (B x).get 0
  have p : μ.pr E = 1 / 2 := by
    unfold E
    rw [miss fair 0 0 (by omega) _ (fun _ _ _ _ _ => trivial), μ.all]
  have q : μ.pr G = μ.pr E / 2 := by
    apply miss fair 1 0 (by omega)
    intro x y a b e
    exact ⟨trivial, by rw [← a, ← b 0 (by decide)]; exact e.2⟩
  have r : μ.pr H = μ.pr G / 2 := by
    apply miss rev 1 0 (by omega)
    intro x y a b g
    unfold G E
    rw [← a, ← b 0 (by decide)]
    exact g
  rw [q, p] at r
  norm_num at r
  apply le_trans r.symm.le
  apply μ.mono
  rintro x ⟨⟨⟨_, z⟩, v⟩, u⟩
  have f : F (A x) (B x) 0 0 = 0 := by
    by_contra h
    exact z (greedy_hit (origin _ _).le (show 0 < F (A x) (B x) 0 0 by omega)).2.2.symm
  have l : F (A x) (B x) 1 0 = 0 := by
    by_contra h
    exact u (greedy_hit ((after_del _ _).trans f).le (by omega)).2.2
  have g : F (A x) (B x) 0 1 = 0 := by
    by_contra h
    exact v (greedy_hit ((after_ins _ _).trans f).le (by omega)).2.2.symm
  exact l.trans g.symm

lemma strict_sum (μ : Law Ω) (A B : Ω → Word Bool) (k : ℕ) :
    μ.pr (fun x => Win (A x) (B x) k) + μ.pr (fun x => Win (B x) (A x) k) =
    μ.pr (fun x => F (A x) (B x) 1 0 ≠ F (A x) (B x) 0 1 ∧ k ≤ snake (A x) (B x) 1 1) := by
  rw [← μ.disjoint_add]
  · congr 1
    funext x
    apply propext
    unfold Win snake
    rw [central, central, transpose_F (B x) (A x) 0 1, transpose_F (B x) (A x) 1 0,
      transpose_F (B x) (A x) 1 1, max_comm (F (A x) (B x) 1 0)]
    omega
  · intro x h g
    have e := g.1
    rw [transpose_F (B x) (A x) 0 1, transpose_F (B x) (A x) 1 0] at e
    exact (not_lt.mpr e.le) h.1

lemma tail_budget (p : ℕ → ℝ) (h : ∀ k, p (k + 1) ≤ p k / 2) (n j : ℕ) :
    (∑ t ∈ range n, p (j + t + 1)) + p (j + n) ≤ p j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← Nat.add_assoc]
    linarith [h (j + n)]

/-- A gap of at least 1/8 for every shorter length n ≥ 2. For lengths
n+3 and n the central cell is always visited. No boundary limit is used. -/
theorem fair_counterexample (fair : Fresh μ A B n) (rev : Fresh μ B A (n + 3))
    (la : ∀ x, (A x).len = n + 3) (lb : ∀ x, (B x).len = n) (hn : 2 ≤ n) :
    (∀ x, 2 < D (A x) (B x)) ∧
    μ.avg (fun x => (snake (A x) (B x) 1 1 : ℝ)) ≤ 7 / 8 ∧ (7 : ℝ) / 8 < 1 := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x
    have l := llen (A x) (B x)
    unfold D del ins; rw [la, lb] at *; omega
  let P := fun k => μ.pr (fun x =>
    F (A x) (B x) 1 0 ≠ F (A x) (B x) 0 1 ∧ k ≤ snake (A x) (B x) 1 1)
  have step (k : ℕ) : P (k + 1) ≤ P k / 2 := by
    have e := central_tail fair rev la lb k
    rw [strict_sum] at e
    exact le_trans (μ.mono (fun _ h => h.2)) e
  have init : P 0 ≤ 7 / 8 := by
    have e := tie_mass fair rev hn (by omega)
    unfold P
    simp only [Nat.zero_le, and_true, Ne]
    rw [μ.compl]; linarith
  rw [μ.tail_sum (fun x => snake (A x) (B x) 1 1) n (by
    intro x
    have := fle (A x) (B x) 1 1
    have l := llen (A x) (B x)
    rw [lb] at l
    change F (A x) (B x) 1 1 - U (A x) (B x) 1 1 ≤ n; omega)]
  have h := tail_budget P step n 0
  simp only [zero_add] at h
  apply le_trans _ ((le_of_add_le_of_nonneg_left h (μ.nonneg _)).trans init)
  apply sum_le_sum
  intro t _
  apply μ.mono
  intro x e
  exact ⟨fun eq => by rw [tie eq] at e; omega, e⟩
end
end Myers
