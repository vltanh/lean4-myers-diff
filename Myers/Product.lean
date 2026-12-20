import Myers.Uniform

/-! Explicit finite product models. The counterexamples below have no
probabilistic premises. A coordinate can be resampled without changing events
or target letters that do not depend on it. -/
namespace Myers
open Finset
open scoped Classical
noncomputable section

structure Weights (α : Type) [Fintype α] where
  q : α → ℝ
  pos : ∀ x, 0 ≤ q x
  norm : ∑ x, q x = 1

variable {ι α : Type} [Fintype ι] [Fintype α]
def iid (w : Weights α) (ι : Type) [Fintype ι] : Law (ι → α) where
  mass x := ∏ i, w.q (x i)
  pos x := prod_nonneg (fun i _ => w.pos _)
  total := by
    have h := Fintype.prod_sum (κ:=fun _ : ι => α) (fun _ i => w.q i)
    simp only [w.norm,prod_const_one] at h
    rw [h]
    exact hasSum_fintype _

def Apart (j : ι) (x y : ι → α) := ∀ k, k ≠ j → x k = y k

lemma resample [Inhabited α] (w : Weights α) (j : ι) (E : (ι → α) → Prop) (f : (ι → α) → α)
    (e : ∀ x y, Apart j x y → E x → E y)
    (u : ∀ x y, Apart j x y → f x = f y)
    (c : ℝ) (p : ∀ x, w.q (f x) = c) :
    (iid w ι).pr (fun x => E x ∧ x j = f x) = (iid w ι).pr E * c := by
  let split := Equiv.piSplitAt j (fun _ => α)
  let plug := fun (t : {i : ι // i ≠ j} → α) a => split.symm (a,t)
  have atj (t a) : plug t a j = a := by
    exact congrArg Prod.fst (split.apply_symm_apply (a,t))
  have apart (t a b) : Apart j (plug t a) (plug t b) := by
    intro i hi
    have g (y : α) : plug t y i = t ⟨i,hi⟩ :=
      congrFun (congrArg Prod.snd (split.apply_symm_apply (y,t))) ⟨i,hi⟩
    exact (g a).trans (g b).symm
  have swap (g : (ι → α) → ℝ) :
      ∑ x, g x = ∑ t, ∑ a, g (plug t a) := by
    rw [← Equiv.sum_comp split.symm g,Fintype.sum_prod_type,sum_comm]
  unfold Law.pr Law.avg
  rw [tsum_fintype,tsum_fintype,swap,swap,sum_mul]
  apply sum_congr rfl
  intro t _
  let y := plug t (f (plug t (default : α)))
  let R := ∏ i ∈ univ.erase j, w.q (y i)
  have h (a) : (iid w ι).mass (plug t a) = w.q a * R := by
    change (∏ i, w.q (plug t a i)) = _
    rw [← mul_prod_erase _ _ (mem_univ j), atj]
    congr 1
    apply prod_congr rfl
    intro i hi
    exact congrArg w.q (apart t a _ i (mem_erase.mp hi).1)
  have ev (a) : E (plug t a) ↔ E y := ⟨e _ _ (apart t a _),e _ _ (apart t _ a)⟩
  have ft (a) : f (plug t a) = f y := u _ _ (apart t a _)
  simp_rw [h,atj,ev,ft]
  by_cases ey : E y
  · simp [mark,ey,← sum_mul,w.norm,p,mul_comm]
  · simp [mark,ey]

def word {n : ℕ} (id : Fin n → ι) (fallback : α) (x : ι → α) : Word α where
  len := n
  get i := if h : i < n then x (id ⟨i,h⟩) else fallback

def bias : Weights Bool := ⟨bitWeight, by intro b; cases b <;> norm_num [bitWeight],
  by norm_num [Fintype.sum_bool,bitWeight]⟩
def fair : Weights Bool := ⟨fun _ => 1/2, by intro; norm_num,by norm_num [Fintype.sum_bool]⟩

theorem actual_biased (n : ℕ) (hn : 256 ≤ n) :
    (17489:ℝ)/10000 < biasedMean (iid bias (Fin n)) (word id false) n := by
  have b : Biased (iid bias (Fin n)) (word id false) n := by
    intro j hj a E past
    simp only [word,dif_pos hj,id_eq]
    apply resample bias ⟨j,hj⟩ E (fun _ => a) _ (fun _ _ _ => rfl) _ (fun _ => rfl)
    intro x y h
    apply past
    intro k hk
    simp only [word,dif_pos (show k < n by omega),id_eq]
    exact h _ (by intro ne; have := congrArg Fin.val ne; simp at this; omega)
  exact (biased_counterexample b (fun _ => rfl) hn).2

lemma fresh_product {n m : ℕ} (a : Fin m → ι) (b : Fin n → ι) (hb : Function.Injective b)
    (disj : ∀ i j, a i ≠ b j) :
    Fresh (iid fair ι) (word a false) (word b false) n := by
  intro i j hi E past
  let f := fun x => (word a false x).get j
  have eq : ∀ x y : ι → Bool, Apart (b ⟨i,hi⟩) x y →
      (word a false x).get = (word a false y).get := by
    intro x y e
    funext k
    simp only [word]
    split
    · exact e _ (disj _ _)
    · rfl
  change (iid fair ι).pr (fun x => E x ∧ (word b false x).get i = f x) = _
  have l (x : ι → Bool) : (word b false x).get i = x (b ⟨i,hi⟩) := by simp [word,hi]
  simp_rw [l]
  rw [div_eq_mul_inv,← one_div]
  apply resample fair (b ⟨i,hi⟩) E f _ _ _ (fun _ => rfl)
  · intro x y e
    apply past x y (eq x y e)
    intro k hk
    simp only [word,dif_pos (show k < n by omega)]
    exact e _ (fun ne => by have := congrArg Fin.val (hb ne); simp at this; omega)
  · exact fun x y e => congrFun (eq x y e) j

theorem actual_fair (n : ℕ) (hn : 2 ≤ n) :
    (iid fair (Fin (n+3) ⊕ Fin n)).avg (fun x =>
      (snake (word Sum.inl false x) (word Sum.inr false x) 1 1 : ℝ)) ≤ 7/8 := by
  have f := fresh_product (ι:=Fin (n+3) ⊕ Fin n) Sum.inl Sum.inr
    (fun _ _ h => Sum.inr.inj h) (fun _ _ => by simp)
  have g := fresh_product (ι:=Fin (n+3) ⊕ Fin n) Sum.inr Sum.inl
    (fun _ _ h => Sum.inl.inj h) (fun _ _ => by simp)
  exact (fair_counterexample f g (fun _ => rfl) (fun _ => rfl) hn).2.1

end
end Myers

namespace Myers
open Finset
noncomputable section
variable {α : Type} [Fintype α] [Inhabited α]

/-- Concrete special case with iid letters and an arbitrary, even adaptive, opponent. -/
theorem product_bound (w : Weights α) {p : ℝ} (low : 0 ≤ p) (hi : p < 1)
    (cap : ∀ x, w.q x ≤ p) (n m : ℕ) (B : (Fin n → α) → Word α)
    (len : ∀ x, (B x).len = m) :
    let μ := iid w (Fin n)
    let A := word (n:=n) id (default : α)
    1 + (n:ℝ) + m + secondMoment μ A B ≤ 4 * meanWork μ A B ∧
    meanWork μ A B ≤ ((rate low hi).K + 1) * (1+(n:ℝ)+m+secondMoment μ A B) := by
  let A := word (n:=n) id (default : α)
  have h : AtomCap (iid w (Fin n)) A n p := by
    intro i hi' a b
    let E := fun x => prefixKey A i x = a
    have e : ∀ x y, Apart (⟨i,hi'⟩ : Fin n) x y → E x → E y := by
      intro x y u v
      change prefixKey A i y = a
      rw [← v]
      funext j
      have l : j.val < n := j.isLt.trans hi'
      simp only [prefixKey,A,word,dif_pos l,id_eq]
      exact (u _ (by intro eq; have := congrArg Fin.val eq; simp at this; omega)).symm
    have q := resample w ⟨i,hi'⟩ E (fun _ => b) e (fun _ _ _ => rfl) (w.q b) (fun _ => rfl)
    have g (x : Fin n → α) : (A x).get i = x ⟨i,hi'⟩ := by simp [A,word,hi']
    simp_rw [g]
    exact q.le.trans (mul_le_mul_of_nonneg_left (cap b) ((iid w _).nonneg E))
  exact strengthened h low hi (fun _ => rfl) len
end
end Myers
