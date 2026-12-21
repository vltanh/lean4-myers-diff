module

public import Myers.Search

/-! Unary inputs, deletion sites and ties between shifted scans. -/

@[expose] public section

namespace Myers
open Finset
noncomputable section

lemma unary_F (n m i j : ℕ) : F (unary n) (unary m) i j = min n m := by
  let P : Path (unary n) (unary m) (min n m) := {
    x := id, y := id
    sx := strictMono_id.strictMonoOn _
    sy := strictMono_id.strictMonoOn _
    hit := by intro r hr; simp [Hit, unary]; omega }
  apply le_antisymm ((attain _ _ _ _).choose.size)
  exact P.leF (fun r _ => ⟨Nat.le_add_right r i, Nat.le_add_right r j⟩)

lemma unary_layer (n m d a : ℕ) :
    layer (unary n) (unary m) 0 0 d (a + 1) = if d = 0 then min n m else 0 := by
  unfold layer
  rw [sum_range_succ']
  have empty (i : ℕ) : snake (unary n) (unary m) (0 + (i + 1)) (0 + (d - (i + 1))) = 0 := by
    simp [snake, U, unary_F]
  simp_rw [empty]
  simp only [sum_const_zero, zero_add]
  simp [snake, U, unary_F]
  split <;> omega

/-- **Remark 3.2** (`rem:unary`). Only the initial scan succeeds. -/
theorem unary_work (n m : ℕ) :
    let d := (n - m) + (m - n)
    D (unary n) (unary m) = d ∧ successes (unary n) (unary m) = min n m ∧
    work (unary n) (unary m) = d * (d + 1) / 2 + (n - m) + 1 + min n m := by
  intro d
  have l : L (unary n) (unary m) = min n m := unary_F _ _ _ _
  have x : del (unary n) (unary m) = n - m := by rw [del, l]; simp [unary]; omega
  have y : ins (unary n) (unary m) = m - n := by rw [ins, l]; simp [unary]; omega
  have h : D (unary n) (unary m) = d := by rw [D, x, y]
  have s : successes (unary n) (unary m) = min n m := by
    unfold successes tri
    simp_rw [unary_layer]
    by_cases e : D (unary n) (unary m) = 0
    · simp [e]
    · simp [e, Nat.pos_of_ne_zero e]
  exact ⟨h, s, by rw [work, s, states, h, x]⟩

theorem unary_count (n : ℕ) :
    D (unary n) (unary (2 * n)) = n ∧
    states (unary n) (unary (2 * n)) = n * (n + 1) / 2 + 1 := by
  have e : D (unary n) (unary (2 * n)) = n := (unary_work n _).1.trans (by omega)
  have l : L (unary n) (unary (2 * n)) = min n (2 * n) := unary_F _ _ _ _
  refine ⟨e, ?_⟩
  rw [states, e, del, l]
  simp only [unary]
  omega

def Flat (a : Word Bool) (i k : ℕ) :=
  ∀ t, t ≤ k → a.get (i + t) = a.get i

theorem off_le (a : Word Bool) (i j : ℕ) : off a i j ≤ a.len := by
  have h := card_filter_le (Ico (U a (dropTwo a i j) 1 0) (F a (dropTwo a i j) 1 0))
    (fun r => kept i j r ≠ r + 1)
  rw [Nat.card_Ico] at h
  have := fle a (dropTwo a i j) 1 0
  have := llen a (dropTwo a i j)
  unfold off; dsimp only; omega

lemma origin (a b : Word Bool) : U a b 0 0 = 0 := by simp [U]

lemma after_del (a b : Word Bool) : U a b 1 0 = F a b 0 0 := by simp [U]

lemma after_ins (a b : Word Bool) : U a b 0 1 = F a b 0 0 := by simp [U]

lemma first_gap {a : Word Bool} {i j : ℕ} (space : i + 12 ≤ j) (endj : j < a.len)
    (bad : ¬Flat a i 11) :
    i ≤ F a (dropTwo a i j) 0 0 ∧ F a (dropTwo a i j) 0 0 < j - 1 := by
  let b := dropTwo a i j
  let f := F a b 0 0
  change i ≤ f ∧ f < j - 1
  constructor
  · by_contra! h
    have e := greedy_end a b 0 0
    change ¬Hit a b f f at e
    apply e
    have bl : b.len = a.len - 2 := rfl
    exact ⟨by omega, by omega, by simp [b, dropTwo, kept, h]⟩
  · by_contra! h
    apply bad
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have g := (greedy_hit (A := a) (B := b) (i := 0) (j := 0)
        (r := i + t) (by rw [origin]; omega) (by change i + t < f; omega)).2.2
      have k : kept i j (i + t) = i + t + 1 := by unfold kept; split_ifs <;> omega
      change a.get (i + t) = a.get (kept i j (i + t)) at g
      rw [k] at g
      exact g.symm.trans (ih (by omega))

/-- A heterogeneous first gap forces realignment up to the second deletion.
The constant suffix block then supplies k off-alignment matches. -/
theorem two_deletions {a : Word Bool} {i j k : ℕ} (space : i + 12 ≤ j)
    (endj : j + k < a.len) (bad : ¬Flat a i 11) (flat : Flat a j k) :
    k ≤ off a i j := by
  let b := dropTwo a i j
  let f := F a b 1 0
  have u : i ≤ U a b 1 0 ∧ U a b 1 0 < j - 1 := by
    rw [after_del]; exact first_gap space (by omega) bad
  have l : i ≤ f := u.1.trans (ule _ _ _ _)
  have g : j - 1 + k ≤ f := by
    by_contra! h
    have e := greedy_end a b 1 0
    change ¬Hit a b (f + 1) f at e
    apply e
    have bl : b.len = a.len - 2 := rfl
    refine ⟨by omega, by omega, ?_⟩
    change a.get (f + 1) = a.get (kept i j f)
    unfold kept
    split_ifs with h1 h2
    · omega
    · rfl
    have t := flat (f + 1 - j) (by omega)
    have s := flat (f + 2 - j) (by omega)
    rw [show j + (f + 1 - j)=f + 1 by omega] at t
    rw [show j + (f + 2 - j)=f + 2 by omega] at s
    exact t.trans s.symm
  have sub : Ico (j - 1) (j - 1 + k) ⊆
      (Ico (U a b 1 0) f).filter (fun r => kept i j r ≠ r + 1) := by
    intro r hr
    obtain ⟨x, y⟩ := mem_Ico.mp hr
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    unfold kept; split_ifs <;> omega
  have v := card_le_card sub
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at v
  exact v

/-- Binary ties force the central scan to fail. This is independent of
the length and does not require a probabilistic model. -/
theorem tie {a b : Word Bool} (h : F a b 1 0 = F a b 0 1) :
    snake a b 1 1 = 0 := by
  let f := F a b 1 0
  let t := F a b 0 0
  have u : U a b 1 1 = f := by simp [U, ← h, f]
  by_contra ne
  have r : f < F a b 1 1 := by unfold snake at ne; omega
  obtain ⟨la, lb, m⟩ := greedy_hit u.le r
  have g : t ≤ f := monoF (by decide) le_rfl
  have step : ∀ j, j ≤ f → t ≤ j → a.get j ≠ b.get j := by
    intro j jle
    induction j with
    | zero =>
      intro ht e
      have q : F a b 0 0 = 0 := Nat.eq_zero_of_le_zero ht
      have p := greedy_end a b 0 0
      rw [q] at p
      exact p ⟨by omega, by omega, e⟩
    | succ j ih =>
      intro tj eq
      by_cases y : t = j + 1
      · have p := greedy_end a b 0 0
        change ¬Hit a b t t at p
        rw [y] at p
        exact p ⟨by omega, by omega, eq⟩
      have ex := (greedy_hit (i := 1) (j := 0) (A := a) (B := b) (r := j)
        (by rw [after_del]; change t ≤ j; omega) (by change j < f; omega)).2.2
      have ey := (greedy_hit (i := 0) (j := 1) (A := a) (B := b) (r := j)
        (by rw [after_ins]; change t ≤ j; omega) (by rw [← h]; change j < f; omega)).2.2
      exact ih (by omega) (by omega) (ey.trans (eq.symm.trans ex))
  have z := step f le_rfl g
  have x : a.get (f + 1) ≠ b.get f := fun e => greedy_end a b 1 0 ⟨la, by omega, e⟩
  have y : a.get f ≠ b.get (f + 1) := by
    have e := greedy_end a b 0 1
    rw [← h] at e
    change ¬Hit a b f (f + 1) at e
    exact fun p => e ⟨by omega, lb, p⟩
  rw [m] at x
  revert x y z
  generalize b.get (f + 1) = v, a.get f = w, b.get f = o
  cases v <;> cases w <;> cases o <;> decide

end
end Myers
