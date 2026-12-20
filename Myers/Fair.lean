import Myers.Biased

/-! The selected central extension on two independent fair words.
We obtain a uniform strict gap, without a limiting interchange. -/
namespace Myers
open Finset
noncomputable section

variable {a b a' b' : Word Bool} {i j k r : ℕ}

lemma transpose_le (a b : Word Bool) (i j : ℕ) : F a b i j ≤ F b a j i := by
  obtain ⟨P,p⟩ := attain a b i j
  let Q : Path b a (F a b i j) := {
    x := P.y, y := P.x, sx := P.sy, sy := P.sx
    hit := fun t ht => ⟨(P.hit t ht).2.1,(P.hit t ht).1,(P.hit t ht).2.2.symm⟩ }
  exact Q.leF (fun t ht => (p t ht).symm)

lemma transpose_F (a b : Word Bool) (i j : ℕ) : F a b i j = F b a j i :=
  le_antisymm (transpose_le a b i j) (transpose_le b a j i)

lemma central (a b : Word Bool) : U a b 1 1 = max (F a b 0 1) (F a b 1 0) := by simp [U]

lemma same_end (u : U a b i j = U a' b' i j) (al : a.len = a'.len) (bl : b.len = b'.len)
    (xa : a.get = a'.get)
    (xb : ∀ t, t ≤ F a b i j+j → b.get t = b'.get t) : F a b i j = F a' b' i j := by
  have e (t : ℕ) (ht : t ≤ F a b i j) :
      Hit a b (t+i) (t+j) ↔ Hit a' b' (t+i) (t+j) := by
    unfold Hit; rw [al,bl,xa,xb _ (by omega)]
  rcases lt_trichotomy (F a b i j) (F a' b' i j) with h|h|h
  · exact False.elim (greedy_end a b i j ((e _ le_rfl).mpr
      (greedy_hit (u ▸ ule a b i j) h)))
  · exact h
  · exact False.elim (greedy_end a' b' i j ((e _ h.le).mp
      (greedy_hit (u.symm ▸ ule a' b' i j) h)))

def Win (a b : Word Bool) (k : ℕ) := F a b 0 1 < F a b 1 0 ∧ k ≤ snake a b 1 1

lemma win_start (w : Win a b k) : U a b 1 1 = F a b 1 0 := by
  rw [central,max_eq_right w.1.le]

lemma stable (h : Win a b k) (al : a.len = a'.len) (bl : b.len = b'.len)
    (xa : a.get = a'.get)
    (xb : ∀ t, t ≤ F a b 1 0 + k → b.get t = b'.get t) :
    F a b 1 0 = F a' b' 1 0 ∧ Win a' b' k := by
  have gt := h.1
  have ee := same_end (i:=0) (j:=0) (by rw [origin,origin]) al bl xa
    (fun t ht => xb t (by have : F a b 0 0 ≤ F a b 1 0 := monoF (by decide) le_rfl; omega))
  have ex := same_end (i:=1) (j:=0) (by rw [after_del,after_del,ee]) al bl xa
    (fun t ht => xb t (by omega))
  have ey := same_end (i:=0) (j:=1) (by rw [after_ins,after_ins,ee]) al bl xa
    (fun t ht => xb t (by omega))
  refine ⟨ex,by omega,?_⟩
  have s := h.2
  unfold snake at s ⊢
  have o := win_start h
  have m : U a' b' 1 1 = F a b 1 0 := by rw [central,← ex,← ey,max_eq_right gt.le]
  by_contra! ne
  have l := ule a' b' 1 1
  have hh : Hit a b (F a' b' 1 1+1) (F a' b' 1 1+1) :=
    greedy_hit (i:=1) (j:=1) (r:=F a' b' 1 1) (by omega) (by omega)
  apply greedy_end a' b' 1 1
  unfold Hit at *
  rw [al,bl,xa, xb _ (by omega)] at hh
  exact hh

variable {Ω : Type} {μ : Law Ω} {A B : Ω → Word Bool} {n m : ℕ}

/-- A fresh bit of B agrees with any specified bit of the other word with
conditional probability one half. The past may use the whole of A. -/
def Fresh (μ : Law Ω) (A B : Ω → Word Bool) (n : ℕ) :=
  ∀ i j : ℕ, i < n → ∀ E : Ω → Prop,
    (∀ x y, (A x).get = (A y).get → (∀ t, t < i → (B x).get t = (B y).get t) → E x → E y) →
    μ.pr (fun x => E x ∧ (B x).get i = (A x).get j) = μ.pr E / 2

lemma win_step (fair : Fresh μ A B n)
    (la : ∀ x, (A x).len = m) (lb : ∀ x, (B x).len = n) (k : ℕ) :
    μ.pr (fun x => Win (A x) (B x) (k+1)) ≤ μ.pr (fun x => Win (A x) (B x) k) / 2 := by
  let key := fun x => F (A x) (B x) 1 0
  let G := fun k x => Win (A x) (B x) k
  have part (t) : μ.pr (G t) = ∑ r ∈ range (n+1), μ.pr (fun x => key x = r ∧ G t x) := by
    rw [μ.fibers]
    have u : ∀ x, key x ∈ range (n+1) := by
      intro x
      have h := fle (A x) (B x) 1 0
      have l := llen (A x) (B x)
      rw [lb] at l
      apply mem_range.mpr; unfold key; omega
    simp [u]
  rw [part (k+1),part k,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro r _
  rw [← div_eq_mul_inv]
  let E := fun x => key x = r ∧ G k x
  have nxt (x : Ω) (e : key x = r ∧ G (k+1) x) :
      E x ∧ r+k+1 < n ∧ (B x).get (r+k+1) = (A x).get (r+k+1) := by
    obtain ⟨u,w⟩ := e
    change Win _ _ _ at w
    have c := win_start w
    change F _ _ _ _ = r at u
    have l := w.2
    unfold snake at l
    have a := greedy_hit (A:=A x) (B:=B x) (i:=1) (j:=1) (r:=r+k)
      (by omega) (by omega)
    rw [← lb x]
    exact ⟨⟨u,w.1,le_trans (Nat.le_succ _) w.2⟩,a.2.1,a.2.2.symm⟩
  by_cases h : r+k+1 < n
  · have e := fair _ (r+k+1) h E (by
      rintro x y xa xb ⟨ex,w⟩
      change F _ _ _ _ = r at ex
      obtain ⟨xy,wy⟩ := stable w (by rw [la,la]) (by rw [lb,lb]) xa
        (fun t ht => xb t (by omega))
      exact ⟨xy.symm.trans ex,wy⟩)
    apply le_trans _ e.le
    exact μ.mono (fun x b => ⟨(nxt x b).1,(nxt x b).2.2⟩)
  · rw [μ.pr_empty _ (fun x b => h (nxt x b).2.1)]
    exact div_nonneg (μ.nonneg _) (by norm_num)

lemma central_tail (fair : Fresh μ A B n) (rev : Fresh μ B A m)
    (la : ∀ x, (A x).len = m) (lb : ∀ x, (B x).len = n) (k : ℕ) :
    μ.pr (fun x => k < snake (A x) (B x) 1 1) ≤
      (μ.pr (fun x => Win (A x) (B x) k) + μ.pr (fun x => Win (B x) (A x) k)) / 2 := by
  rw [add_div]
  apply le_trans _ (add_le_add (win_step fair la lb k) (win_step rev lb la k))
  apply le_trans _ (μ.union _ _)
  apply μ.mono
  intro x h
  rcases lt_trichotomy (F (A x) (B x) 0 1) (F (A x) (B x) 1 0) with l|l|l
  · exact Or.inl ⟨l,h⟩
  · rw [tie l.symm] at h; omega
  · right
    unfold Win snake
    rw [central,transpose_F (B x) (A x) 0 1,transpose_F (B x) (A x) 1 0,
        transpose_F (B x) (A x) 1 1,max_comm]
    unfold snake at h
    rw [central] at h
    exact ⟨l,h⟩

end
end Myers
