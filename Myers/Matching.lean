import Myers.Basic

/-! Composing prefixes via common indices in the second word. -/
namespace Myers
open Finset
variable {α : Type} {A B : Word α} {q k n r s i j d : ℕ}

private def splice (f g : ℕ → ℕ) (r s t : ℕ) :=
  if t < r then f t else g (t-r+s)

private lemma splice_mono {f g : ℕ → ℕ} (hf : StrictMonoOn f (range k : Finset ℕ))
    (hg : StrictMonoOn g (range n : Finset ℕ)) (hr : r < k) (hs : s < n)
    (eq : f r = g s) :
    StrictMonoOn (splice f g r s) (range (r+(n-s)) : Finset ℕ) := by
  intro u hu v hv huv
  simp only [mem_coe,mem_range] at hu hv
  unfold splice
  split_ifs with a b
  · exact hf (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) huv
  · have h := hf (mem_range.mpr (by omega)) (mem_range.mpr hr) a
    by_cases e : v-r+s = s
    · rw [e, ← eq]; exact h
    · exact (h.trans_eq eq).trans
        (hg (mem_range.mpr hs) (mem_range.mpr (by omega)) (by omega))
  · omega
  · exact hg (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by omega)

/-- No prefix can have more matches at a shared pair than an optimal path. -/
lemma shared (R : Path A B k) (Q : Path A B (L A B)) (hr : r < k) (hs : s < L A B)
    (ex : R.x r = Q.x s) (ey : R.y r = Q.y s) : r ≤ s := by
  let V : Path A B (r + (L A B - s)) := {
    x := splice R.x Q.x r s
    y := splice R.y Q.y r s
    sx := splice_mono R.sx Q.sx hr hs ex
    sy := splice_mono R.sy Q.sy hr hs ey
    hit := by
      intro t ht
      unfold splice
      split
      · exact R.hit t (by omega)
      · exact Q.hit _ (by omega) }
  have := V.opt
  omega

/-- The two images of a strictly increasing, fixed-point-free self-matching. -/
def Ordered (a : ℕ → α) (X Y : Finset ℕ) : Prop :=
  ∃ (T : Finset ℕ) (f g : ℕ → ℕ), StrictMonoOn f T ∧ StrictMonoOn g T ∧
    X = T.image f ∧ Y = T.image g ∧
    ∀ t ∈ T, f t ≠ g t ∧ a (f t) = a (g t)

/-- Every witness losing at most h positions has width at most z. -/
def Narrow (A : Word α) (h z : ℕ) : Prop :=
  ∀ u w : ℕ, u+w ≤ A.len → ∀ X Y : Finset ℕ, X ⊆ Ico u (u+w) →
    Y ⊆ Ico u (u+w) → Ordered A.get X Y → w ≤ X.card + h → w ≤ z

def Path.block (P : Path A B n) (q k : ℕ) := (Ico q k).image P.y

lemma block_card (P : Path A B n) (h : k ≤ n) : (P.block q k).card = k-q := by
  unfold Path.block
  rw [card_image_of_injOn, Nat.card_Ico]
  intro u hu v hv eq
  apply P.sy.injOn _ _ eq
  · exact mem_range.mpr ((mem_Ico.mp hu).2.trans_le h)
  · exact mem_range.mpr ((mem_Ico.mp hv).2.trans_le h)

lemma block_sub (P : Path A B n) (h : k ≤ n)
    (hy : ∀ t, t < n → P.y t ≤ t+d) : P.block q k ⊆ Ico q (k+d) := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨a,b⟩ := mem_Ico.mp ht
  have := rank_le P.sy (b.trans_le h)
  have := hy t (b.trans_le h)
  apply mem_Ico.mpr; omega

lemma lift_block (P : Path A B n) (h : k ≤ n) (T : Finset ℕ) (ht : T ⊆ P.block q k) :
    ∃ f : ℕ → ℕ, StrictMonoOn f T ∧ ∀ t ∈ T, q ≤ f t ∧ f t < k ∧ P.y (f t) = t := by
  classical
  have hh : ∀ t, ∃ r, t ∈ T → q ≤ r ∧ r < k ∧ P.y r = t := by
    intro t
    by_cases a : t ∈ T
    · obtain ⟨r,hr,e⟩ := mem_image.mp (ht a)
      exact ⟨r,fun _ => ⟨(mem_Ico.mp hr).1,(mem_Ico.mp hr).2,e⟩⟩
    · exact ⟨0,fun x => False.elim (a x)⟩
  choose f hf using hh
  refine ⟨f,?_,hf⟩
  intro a ha b hb hab
  obtain ⟨_,r,ex⟩ := hf a ha
  obtain ⟨_,s,ey⟩ := hf b hb
  have u : P.y (f a) < P.y (f b) := by omega
  by_contra hn
  by_cases e : f a = f b
  · rw [e] at u; omega
  have := P.sy (mem_range.mpr (s.trans_le h)) (mem_range.mpr (r.trans_le h))
    (by omega)
  omega

private lemma project (P : Path A B n) (h : k ≤ n) (T : Finset ℕ)
    (f : ℕ → ℕ) (hf : StrictMonoOn f T)
    (b : ∀ t ∈ T, q ≤ f t ∧ f t < k ∧ P.y (f t) = t)
    (hx : ∀ t, t < n → P.x t ≤ t+d) :
    StrictMonoOn (P.x ∘ f) T ∧ (T.image (P.x ∘ f)) ⊆ Ico q (min A.len (k+d)) := by
  constructor
  · intro a ha b' hb hab
    exact P.sx (mem_range.mpr ((b a ha).2.1.trans_le h))
      (mem_range.mpr ((b b' hb).2.1.trans_le h)) (hf ha hb hab)
  · intro x h'
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h'
    obtain ⟨l,u,_⟩ := b t ht
    have := (P.hit _ (u.trans_le h)).1
    have := rank_le P.sx (u.trans_le h)
    have := hx _ (u.trans_le h)
    apply mem_Ico.mpr; simp only [Function.comp_apply]; omega

lemma compare_paths {z : ℕ} (R : Path A B k) (Q : Path A B (L A B))
    (h : q ≤ k) (hr : R.fits d d) (hq : Q.fits d d)
    (disjoint : ∀ r s, q ≤ r → r < k → q ≤ s → s < k →
      R.y r = Q.y s → R.x r ≠ Q.x s)
    (hn : Narrow A (2*d) z) : k ≤ q+z := by
  let T := R.block q k ∩ Q.block q k
  have u := R.opt
  have size : k ≤ T.card + q + d := by
    have sub : R.block q k ∪ Q.block q k ⊆ Ico q (k+d) :=
      union_subset (block_sub R le_rfl (fun t a => (hr t a).2))
        (block_sub Q u (fun t a => (hq t a).2))
    have g := card_le_card sub
    rw [Nat.card_Ico] at g
    have c := card_union_add_card_inter (R.block q k) (Q.block q k)
    rw [block_card R le_rfl, block_card Q u] at c
    unfold T; omega
  obtain ⟨f,mf,bf⟩ := lift_block R le_rfl T inter_subset_left
  obtain ⟨g,mg,bg⟩ := lift_block Q u T inter_subset_right
  obtain ⟨fx,sx⟩ := project R le_rfl T f mf bf (fun t a => (hr t a).1)
  obtain ⟨gx,sy⟩ := project Q u T g mg bg (fun t a => (hq t a).1)
  have ord : Ordered A.get (T.image (R.x ∘ f)) (T.image (Q.x ∘ g)) := by
    refine ⟨T,_,_,fx,gx,rfl,rfl,?_⟩
    intro t ht
    obtain ⟨a,b,c⟩ := bf t ht
    obtain ⟨l,m,o⟩ := bg t ht
    have eq := c.trans o.symm
    refine ⟨disjoint _ _ a b l m eq,?_⟩
    exact (R.hit _ b).2.2.trans ((congrArg B.get eq).trans (Q.hit _ (m.trans_le u)).2.2.symm)
  have len := R.size
  let w := min A.len (k+d)-q
  have e : q+w = min A.len (k+d) := by unfold w; omega
  rw [← e] at sx sy
  have t := hn q w (by omega) _ _ sx sy ord (by
    rw [card_image_of_injOn fx.injOn]; omega)
  omega

end Myers
