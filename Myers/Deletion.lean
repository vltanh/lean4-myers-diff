import Myers.Columns

/-! A second, conditioned experiment. The two words are independent *before*
conditioning. They have lengths n+1 and n. -/
namespace Myers.Conditioned
open Finset Columns
noncomputable section

variable {α : Type} {n r : ℕ}

abbrev Ix (n : ℕ) := Fin (n+1) ⊕ Fin (n+1)
def index (n t : ℕ) : Fin (n+1) := if h : t ≤ n then ⟨t,Nat.lt_succ_of_le h⟩ else 0
def left (n t : ℕ) : Ix n := Sum.inl (index n t)
def right (n t : ℕ) : Ix n := Sum.inr (index n t)
def a (x : Ix n → α) : Word α := ⟨n+1,x ∘ left n⟩
def b (x : Ix n → α) : Word α := ⟨n,x ∘ right n⟩
def full (x : Ix n → α) := L (a x) (b x) = n
def start (x : Ix n → α) := F (a x) (b x) 0 0
def skip (r t : ℕ) := if t < r then t else t+1
def col (n r t : ℕ) := left n (skip r t)
def alignment (r : ℕ) (x : Ix n → α) := ∀ t < n, x (col n r t) = x (right n t)

lemma skipMono (r : ℕ) : StrictMono (skip r) := by
  intro i j hij; unfold skip; split_ifs <;> omega

lemma skips {t : ℕ} (h : t < n) : skip r t ≤ n := by unfold skip; split <;> omega

lemma indexInj {i j : ℕ} (l : i ≤ n) (u : j ≤ n) (e : index n i = index n j) : i = j := by
  simpa [index,l,u] using congrArg Fin.val e

lemma inj_col (n r : ℕ) : Set.InjOn (col n r) (range n : Finset ℕ) := by
  intro i hi j hj e
  apply (skipMono r).injective
  exact indexInj (skips (mem_range.mp hi)) (skips (mem_range.mp hj)) (Sum.inl.inj e)

lemma inj_right (n : ℕ) : Set.InjOn (right n) (range n : Finset ℕ) := by
  intro i hi j hj e
  exact indexInj (mem_range.mp hi).le (mem_range.mp hj).le (Sum.inr.inj e)

lemma skip_hit {x : Ix n → α} (h : alignment r x) : full x := by
  let P : Path (a x) (b x) n := {
    x := skip r, y := id, sx := (skipMono r).strictMonoOn _, sy := strictMono_id.strictMonoOn _
    hit := fun t ht => ⟨Nat.lt_succ_of_le (skips ht),ht,h t ht⟩ }
  exact le_antisymm ((llen (a x) (b x)).trans (min_le_right _ _)) P.opt

lemma aligned {x : Ix n → α} (h : full x) :
    start x ≤ n ∧ alignment (start x) x := by
  change L (a x) (b x) = n at h
  have m : F (a x) (b x) 1 0 = n := by
    have p : Path (a x) (b x) (L (a x) (b x)) := (attain (a x) (b x) _ _).choose
    have q := p.leF (optimal_fits p)
    have hd : del (a x) (b x) = 1 := by unfold del; rw [h]; simp [a]
    have hi : ins (a x) (b x) = 0 := by unfold ins; rw [h]; simp [b]
    rw [hd,hi] at q
    exact (le_antisymm (fle _ _ _ _) q).trans h
  refine ⟨(fle _ _ _ _).trans h.le,?_⟩
  intro t ht
  unfold col skip
  split
  · exact (greedy_hit (A:=a x) (B:=b x) (i:=0) (j:=0) (r:=t)
      (by simp [U]) (by assumption)).2.2
  · apply (greedy_hit (A:=a x) (B:=b x) (i:=1) (j:=0) (r:=t)
      (by simp [U]; unfold start at *; omega) (by omega)).2.2

def spec (r : ℕ) (u v : α) (t : ℕ) : Option α :=
  if t = r then some v else if t = r+1 then some u else none

def event (n r : ℕ) (u v : α) (x : Ix n → α) :=
  test (col n r) (right n) (spec r u v) (range n) x ∧ x (left n r) = u

lemma extra {x : Ix n → α} {u v : α} (ne : u ≠ v) (hr : r+1 < n)
    (e : event n r u v x) :
    start x = r ∧ full x ∧ n < successes (a x) (b x) := by
  have g : alignment r x := fun t ht => (e.1 t (mem_range.mpr ht)).1
  have opt := skip_hit g
  have z := (e.1 r (mem_range.mpr (by omega))).2 v (by simp [spec])
  have y := (e.1 (r+1) (mem_range.mpr hr)).2 u (by simp [spec])
  have f : F (a x) (b x) 0 0 = r := by
    apply le_antisymm
    · by_contra! l
      have h := (greedy_hit (A:=a x) (B:=b x) (i:=0) (j:=0) (r:=r)
        (by simp [U]) l).2.2
      exact ne (e.2.symm.trans (h.trans z))
    · by_contra! l
      let t := F (a x) (b x) 0 0
      have m := g t (by unfold t; omega)
      unfold col skip at m
      rw [if_pos (show t < r from l)] at m
      apply greedy_end (a x) (b x) 0 0
      exact ⟨by change t < n+1; unfold t; omega,by change t < n; unfold t; omega,m⟩
  have l : r < F (a x) (b x) 0 1 := by
    by_contra! le
    have m : r ≤ F (a x) (b x) 0 1 := f ▸ monoF le_rfl (by decide)
    have t := greedy_end (a x) (b x) 0 1
    rw [le_antisymm le m] at t
    exact t ⟨by simp [a]; omega,hr,e.2.trans y.symm⟩
  refine ⟨f,opt,?_⟩
  unfold full at opt
  have hd : del (a x) (b x) = 1 := by unfold del; rw [opt]; simp [a]
  have hi : ins (a x) (b x) = 0 := by unfold ins; rw [opt]; simp [b]
  have p : Path (a x) (b x) (L (a x) (b x)) := (attain (a x) (b x) _ _).choose
  have m := p.leF (optimal_fits p)
  rw [hd,hi,opt] at m
  simp [successes,D,hd,hi,tri,layer,sum_range_succ,snake,U,f]
  omega

variable [Fintype α] [Inhabited α] (w : Weights α)

lemma full_upper (n : ℕ) :
    (iid w (Ix n)).pr full ≤ (n+1:ℝ) * collision w ^ n := by
  apply le_trans ((iid w (Ix n)).cover (range (n+1)) full
    (fun r => test (col n r) (right n) (fun _ => none) (range n)) (by
      intro x h
      exact ⟨start x,mem_range.mpr (Nat.lt_succ_of_le (aligned h).1),
        fun i hi => ⟨(aligned h).2 i (mem_range.mp hi),by simp⟩⟩))
  have t (r : ℕ) := independent w (col n r) (right n) (fun _ => none)
    (range n) (inj_col _ _) (inj_right _) (fun _ _ => by simp [col,left,right])
  simp_rw [t]
  simp [factor]

lemma event_prob (hr : r+1 < n) (u v : α) :
    (iid w (Ix n)).pr (event n r u v) =
      collision w ^ (n-2) * w.q v ^ 2 * w.q u ^ 2 * w.q u := by
  unfold event
  have rest : Free (left n r) (test (col n r) (right n) (spec r u v) (range n)) := by
    apply test_free
    intro t ht
    refine ⟨?_,by simp [left,right]⟩
    intro h
    have z : skip r t = r := indexInj (skips (mem_range.mp ht)) (by omega) (Sum.inl.inj h)
    unfold skip at z; split at z <;> omega
  rw [force w _ _ u rest,independent w _ _ _ _ (inj_col _ _) (inj_right _)
    (fun _ _ => by simp [col,left,right])]
  let S := ((range n).erase r).erase (r+1)
  have ex : r ∈ range n := mem_range.mpr (by omega)
  have ey : r+1 ∈ (range n).erase r := mem_erase.mpr ⟨by omega,mem_range.mpr hr⟩
  have card : S.card = n-2 := by
    unfold S; rw [card_erase_of_mem ey,card_erase_of_mem ex,card_range]; omega
  have z : (∏ t ∈ S, factor w (spec r u v t)) = collision w ^ (n-2) := by
    rw [← card, ← prod_const]
    apply prod_congr rfl
    intro t ht
    obtain ⟨ne,p⟩ := mem_erase.mp ht
    simp [spec,ne,(mem_erase.mp p).1,factor]
  rw [← mul_prod_erase _ _ ex,← mul_prod_erase _ _ ey,z]
  rw [show spec r u v r = some v by simp [spec], show spec r u v (r+1) = some u by simp [spec]]
  simp only [factor]
  ring

end
end Myers.Conditioned
