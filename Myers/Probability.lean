import Myers.Search
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Discrete probability spaces with arbitrary (possibly countably infinite)
support. All expectations used below have explicit summability proofs. -/
namespace Myers
open Finset
noncomputable section
open scoped Classical

structure Law (Ω : Type) where
  mass : Ω → ℝ
  pos : ∀ x, 0 ≤ mass x
  total : HasSum mass 1

variable {Ω α : Type}

def mark (P : Prop) : ℝ := if P then 1 else 0

namespace Law
variable (μ : Law Ω)
def avg (f : Ω → ℝ) := ∑' x, μ.mass x * f x
def pr (E : Ω → Prop) := μ.avg (fun x => mark (E x))

lemma finite_avg {f : Ω → ℝ} {C : ℝ} (h : ∀ x, 0 ≤ f x ∧ f x ≤ C) :
    Summable (fun x => μ.mass x * f x) :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (μ.pos x) (h x).1)
    (fun x => mul_le_mul_of_nonneg_left (h x).2 (μ.pos x)) (μ.total.summable.mul_right C)

lemma marks (E : Ω → Prop) : Summable (fun x => μ.mass x * mark (E x)) := by
  apply μ.finite_avg (C:=1)
  intro x; unfold mark; split <;> norm_num

lemma mono {E G : Ω → Prop} (h : ∀ x, E x → G x) : μ.pr E ≤ μ.pr G := by
  apply (μ.marks E).tsum_le_tsum _ (μ.marks G)
  intro x
  apply mul_le_mul_of_nonneg_left _ (μ.pos x)
  unfold mark
  specialize h x
  split_ifs <;> first | norm_num; done | tauto

lemma nonneg (E : Ω → Prop) : 0 ≤ μ.pr E := by
  apply tsum_nonneg
  intro x
  apply mul_nonneg (μ.pos x)
  change 0 ≤ mark (E x)
  unfold mark; split <;> norm_num

lemma const_avg (c : ℝ) : μ.avg (fun _ => c) = c := by
  simpa using (μ.total.mul_right c).tsum_eq

lemma prob_le_one (E : Ω → Prop) : μ.pr E ≤ 1 := by
  refine (μ.mono (G:=fun _ => True) (fun _ _ => trivial)).trans ?_
  simp [pr,mark,μ.const_avg]

lemma pr_empty (E : Ω → Prop) (h : ∀ x, ¬ E x) : μ.pr E = 0 := by
  simp [pr,mark,h,μ.const_avg]

lemma union (E G : Ω → Prop) : μ.pr (fun x => E x ∨ G x) ≤ μ.pr E + μ.pr G := by
  unfold pr avg
  rw [← (μ.marks E).tsum_add (μ.marks G)]
  apply (μ.marks (fun x => E x ∨ G x)).tsum_le_tsum _ ((μ.marks E).add (μ.marks G))
  intro x
  have := μ.pos x
  by_cases e : E x <;> by_cases g : G x <;> simp [mark,e,g]; linarith

lemma cover {ι : Type} (S : Finset ι) (E : Ω → Prop) (G : ι → Ω → Prop)
    (h : ∀ x, E x → ∃ i ∈ S, G i x) :
    μ.pr E ≤ ∑ i ∈ S, μ.pr (G i) := by
  refine (μ.mono h).trans ?_
  clear h
  induction S using Finset.induction_on with
  | empty => simp [pr,mark,μ.const_avg]
  | @insert i S hi ih =>
    rw [sum_insert hi]
    refine le_trans ?_ (add_le_add le_rfl ih)
    apply le_trans _ (μ.union (G i) (fun x => ∃ j ∈ S, G j x))
    apply μ.mono
    intro x hx
    obtain ⟨j,hj,p⟩ := hx
    rcases mem_insert.mp hj with rfl|g
    · exact Or.inl p
    · exact Or.inr ⟨_,g,p⟩

end Law

/-- Past information, including events specified by equalities between
earlier coordinates. -/
def Past (A : Ω → Word α) (i : ℕ) (E : Ω → Prop) :=
  ∀ x y, (∀ j, j < i → (A x).get j = (A y).get j) → E x → E y

/-- Conditional match bound against a previously revealed letter.
Only this consequence of the paper's conditional atom cap is needed. -/
def Source (μ : Law Ω) (A : Ω → Word α) (N : ℕ) (p : ℝ) :=
  ∀ i j : ℕ, i < N → j < i → ∀ E : Ω → Prop, Past A i E →
    μ.pr (fun x => E x ∧ (A x).get i = (A x).get j) ≤ μ.pr E * p

end
end Myers

namespace Myers
open Finset
noncomputable section
open scoped Classical
variable {Ω α : Type} (μ : Law Ω)

/-- Sum over finitely many fibers. This avoids any finiteness assumption on the alphabet. -/
lemma Law.fibers {ι : Type} (S : Finset ι) (key : Ω → ι) (E : Ω → Prop) :
    (∑ i ∈ S, μ.pr (fun x => key x = i ∧ E x)) =
    μ.pr (fun x => key x ∈ S ∧ E x) := by
  unfold Law.pr Law.avg
  rw [← Summable.tsum_finsetSum (f := fun i x => μ.mass x * mark (key x = i ∧ E x))
    (s := S) (fun i _ => μ.marks _)]
  apply tsum_congr
  intro x
  rw [← mul_sum]
  congr 1
  by_cases h : E x
  · simp [mark,h]
  · simp [mark,h]

def prefixKey (A : Ω → Word α) (i : ℕ) (x : Ω) (j : Fin i) := (A x).get j.val

/-- The paper's conditional atom hypothesis (also at zero-mass prefixes). -/
def AtomCap (A : Ω → Word α) (N : ℕ) (p : ℝ) :=
  ∀ i : ℕ, i < N → ∀ (a : Fin i → α) (b : α),
    μ.pr (fun x => prefixKey A i x = a ∧ (A x).get i = b) ≤
    μ.pr (fun x => prefixKey A i x = a) * p

variable {μ} {A : Ω → Word α} {N : ℕ} {p : ℝ}

lemma AtomCap.source (cap : AtomCap μ A N p) (hp : 0 ≤ p) : Source μ A N p := by
  intro i j hi hj E hE
  let key := prefixKey A i
  let G := fun x => E x ∧ (A x).get i = (A x).get j
  refine (μ.marks G).tsum_le_of_sum_le (fun s => ?_)
  let S := s.image key
  have hpart : (∑ x ∈ s, μ.mass x * mark (G x)) ≤ μ.pr (fun x => key x ∈ S ∧ G x) := by
    have eq : (∑ x ∈ s, μ.mass x * mark (G x)) =
        ∑ x ∈ s, μ.mass x * mark (key x ∈ S ∧ G x) := by
      apply sum_congr rfl
      intro x hx
      simp [show key x ∈ S from mem_image_of_mem key hx]
    rw [eq]
    apply (μ.marks _).sum_le_tsum
    intro x _
    apply mul_nonneg (μ.pos x)
    unfold mark; split <;> norm_num
  apply hpart.trans
  rw [← μ.fibers S key G]
  have b : μ.pr (fun x => key x ∈ S ∧ E x) ≤ μ.pr E := μ.mono (fun _ h => h.2)
  apply le_trans _ (mul_le_mul_of_nonneg_right b hp)
  rw [← μ.fibers S key E, sum_mul]
  apply sum_le_sum
  intro a _
  by_cases e : ∃ x, key x = a ∧ E x
  · obtain ⟨x,xa,ex⟩ := e
    have h0 : ∀ y, key y = a → E y := by
      intro y ya
      apply hE x y _ ex
      intro t ht
      exact congrFun (xa.trans ya.symm) ⟨t,ht⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (μ.mono (E:=fun y => key y = a) (fun y hy => ⟨hy,h0 y hy⟩)) hp)
    refine le_trans (μ.mono ?_) (cap i hi a (a ⟨j,hj⟩))
    intro y hy
    exact ⟨hy.1,hy.2.2.trans (congrFun hy.1 ⟨j,hj⟩)⟩
  · rw [μ.pr_empty (fun x => key x = a ∧ G x) (fun x hx => e ⟨x,hx.1,hx.2.1⟩)]
    exact mul_nonneg (μ.nonneg _) hp

end
end Myers

/-! Reveal the greatest endpoint last. Only the index sets are fixed.
There is no independence assumption on the outcomes of successive comparisons. -/
namespace Myers
open Finset
noncomputable section
variable {Ω α : Type} {A : Ω → Word α} {μ : Law Ω} {N : ℕ} {p : ℝ}
  {X Y T : Finset ℕ} {f : ℕ → ℕ}

lemma Ordered.size {a : ℕ → α} (o : Ordered a X Y) : X.card = Y.card := by
  obtain ⟨T,f,g,h,k,rfl,rfl,-⟩ := o
  rw [card_image_of_injOn h.injOn, card_image_of_injOn k.injOn]

lemma Ordered.past {i : ℕ} (x : ∀ t ∈ X, t < i) (y : ∀ t ∈ Y, t < i) :
    Past A i (fun w => Ordered (A w).get X Y) := by
  rintro a b eq ⟨T,f,g,h,k,rfl,rfl,u⟩
  refine ⟨T,f,g,h,k,rfl,rfl,fun t ht => ⟨(u t ht).1,?_⟩⟩
  rw [← eq (f t) (x _ (mem_image_of_mem f ht)), ← eq (g t) (y _ (mem_image_of_mem g ht))]
  exact (u t ht).2

private lemma imax (m : StrictMonoOn f T) (h : T.Nonempty) (e : (T.image f).Nonempty) :
    (T.image f).max' e = f (T.max' h) := by
  apply le_antisymm
  · obtain ⟨a,ha,eq⟩ := mem_image.mp (max'_mem (T.image f) e)
    rw [← eq]
    exact m.monotoneOn ha (max'_mem _ _) (le_max' T a ha)
  · exact le_max' _ _ (mem_image_of_mem f (max'_mem _ _))

private lemma erase_im (m : StrictMonoOn f T) {t : ℕ} (h : t ∈ T) :
    (T.image f).erase (f t) = (T.erase t).image f := by
  ext i
  constructor
  · intro hi
    obtain ⟨ne,u⟩ := mem_erase.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp u
    exact mem_image_of_mem _ (mem_erase.mpr ⟨fun e => ne (congrArg f e),hx⟩)
  · intro hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨ne,u⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨fun e => ne (m.injOn u h e),mem_image_of_mem _ u⟩

lemma Ordered.pop {a : ℕ → α} (o : Ordered a X Y) (x : X.Nonempty) (y : Y.Nonempty) :
    X.max' x ≠ Y.max' y ∧ a (X.max' x) = a (Y.max' y) ∧
    Ordered a (X.erase (X.max' x)) (Y.erase (Y.max' y)) := by
  obtain ⟨T,f,g,h,k,rfl,rfl,u⟩ := o
  have e : T.Nonempty := by
    obtain ⟨_,b⟩ := x
    obtain ⟨i,hi,-⟩ := mem_image.mp b
    exact ⟨i,hi⟩
  have ht := max'_mem T e
  rw [imax h e x,imax k e y,erase_im h ht,erase_im k ht]
  refine ⟨(u _ ht).1,(u _ ht).2,T.erase (T.max' e),f,g,?_,?_,rfl,rfl,?_⟩
  · exact fun _ a _ b l => h (mem_erase.mp a).2 (mem_erase.mp b).2 l
  · exact fun _ a _ b l => k (mem_erase.mp a).2 (mem_erase.mp b).2 l
  · exact fun i hi => u i (mem_erase.mp hi).2

lemma pair_bound (src : Source μ A N p) (hp : 0 ≤ p)
    (hx : ∀ i ∈ X, i < N) (hy : ∀ i ∈ Y, i < N) :
    μ.pr (fun w => Ordered (A w).get X Y) ≤ p^X.card := by
  generalize hk : X.card = k
  induction k generalizing X Y with
  | zero => rw [pow_zero]; exact μ.prob_le_one _
  | succ k ih =>
    by_cases e : ∃ w, Ordered (A w).get X Y
    case neg =>
      rw [μ.pr_empty _ (fun w h => e ⟨w,h⟩)]
      positivity
    obtain ⟨w,hw⟩ := e
    have sz := hw.size
    have x : X.Nonempty := card_pos.mp (by omega)
    have y : Y.Nonempty := card_pos.mp (by omega)
    let i := X.max' x
    let j := Y.max' y
    let E := fun w => Ordered (A w).get (X.erase i) (Y.erase j)
    have l (t) (ht : t ∈ X.erase i) : t < i :=
      lt_of_le_of_ne (le_max' X _ (mem_erase.mp ht).2) (mem_erase.mp ht).1
    have r (t) (ht : t ∈ Y.erase j) : t < j :=
      lt_of_le_of_ne (le_max' Y _ (mem_erase.mp ht).2) (mem_erase.mp ht).1
    have hi : i < N := hx _ (max'_mem _ _)
    have hj : j < N := hy _ (max'_mem _ _)
    have sub : μ.pr E ≤ p^k := ih (X:=X.erase i) (Y:=Y.erase j)
      (fun t h => (l t h).trans hi) (fun t h => (r t h).trans hj)
      (by rw [card_erase_of_mem (show i ∈ X from max'_mem _ _),hk]; omega)
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right sub hp)
    rcases lt_or_gt_of_ne (show i ≠ j from (hw.pop x y).1) with h|h
    · apply le_trans _ (src j i hj h E (Ordered.past (fun t b => (l t b).trans h) r))
      exact μ.mono fun _ a => ⟨(a.pop x y).2.2,(a.pop x y).2.1.symm⟩
    · apply le_trans _ (src i j hi h E (Ordered.past l (fun t b => (r t b).trans h)))
      exact μ.mono fun _ a => ⟨(a.pop x y).2.2,(a.pop x y).2.1⟩

end
end Myers

/-! Weight each kept coordinate by a and each omitted coordinate by b.
Summing over all pairs of subsets replaces a separate entropy estimate. -/
namespace Myers
open Finset Real
noncomputable section

structure Rate (p : ℝ) where
  a : ℝ
  b : ℝ
  a0 : 0 ≤ a
  sq : a^2 = p
  b0 : 0 < b
  lt : a+b < 1

variable {p : ℝ} (v : Rate p)
def rate (h : 0 ≤ p) (u : p < 1) : Rate p := by
  have a : √p < 1 := by nlinarith [sq_sqrt h, sqrt_nonneg p]
  exact ⟨√p,(1-√p)/2,sqrt_nonneg p,sq_sqrt h,by linarith,by linarith⟩

namespace Rate
def c := -log (v.a + v.b)
def r := -log v.b
lemma pos : 0 < v.c := neg_pos.mpr (log_neg (by linarith [v.a0,v.b0]) v.lt)
lemma rp : 0 < v.r := neg_pos.mpr (log_neg v.b0 (by linarith [v.lt,v.a0]))
lemma pp (v : Rate p) : 0 ≤ p := le_trans (sq_nonneg v.a) v.sq.le

def weight (w : ℕ) (X : Finset ℕ) := v.a^X.card * v.b^(w-X.card)

lemma weights (S : Finset ℕ) :
    ∑ X ∈ S.powerset, v.weight S.card X = (v.a+v.b)^S.card := by
  have z := prod_add (fun _ : ℕ => v.a) (fun _ : ℕ => v.b) S
  simp only [prod_const] at z
  rw [z]
  apply sum_congr rfl
  intro X h
  rw [card_sdiff_of_subset (mem_powerset.mp h)]
  rfl

def Dense (w k : ℕ) := 2 * v.r * ((w-k : ℕ) : ℝ) ≤ v.c * w

lemma charge {X Y : Finset ℕ} {w : ℕ} {t : ℝ}
    (ht : t ≤ v.c*w) (hd : v.Dense w X.card) (h : X.card = Y.card) :
    exp (t-2*v.c*w) * p^X.card ≤ v.weight w X * v.weight w Y := by
  have l : exp (t-2*v.c*w) ≤ (v.b^(w-X.card))^2 := by
    rw [← exp_log v.b0, ← exp_nat_mul, ← exp_nat_mul, Real.exp_le_exp]
    unfold Dense r at hd
    push_cast
    nlinarith
  apply le_trans (mul_le_mul_of_nonneg_right l (pow_nonneg v.pp _))
  unfold weight
  have eq : p^X.card = (v.a^X.card)^2 := by
    calc
      _ = (v.a^2)^X.card := congrArg (fun u : ℝ => u^X.card) v.sq.symm
      _ = _ := by rw [← pow_mul,← pow_mul, mul_comm]
  rw [← h,eq]
  exact le_of_eq (by ring)

variable {Ω α : Type} {A : Ω → Word α} {μ : Law Ω} {N : ℕ}

def localBad (t : ℝ) (u w : ℕ) (a : Word α) :=
  u+w ≤ a.len ∧ t ≤ v.c*w ∧ ∃ X ∈ (Ico u (u+w)).powerset,
  ∃ Y ∈ (Ico u (u+w)).powerset, v.Dense w X.card ∧ Ordered a.get X Y

def bad (t : ℝ) (a : Word α) :=
  ∃ u ∈ range (a.len+1), ∃ w ∈ range (a.len+1), v.localBad t u w a

lemma local_tail (src : Source μ A N p) (len : ∀ x, (A x).len = N)
    (t : ℝ) (u w : ℕ) :
    μ.pr (fun x => v.localBad t u w (A x)) ≤ exp (-t) := by
  let S := Ico u (u+w)
  let G := fun (X Y : Finset ℕ) (x : Ω) =>
    u+w ≤ (A x).len ∧ t ≤ v.c*w ∧ v.Dense w X.card ∧ Ordered (A x).get X Y
  have ws : ∑ X ∈ S.powerset, v.weight w X = (v.a+v.b)^w := by
    have z := v.weights S
    rw [show S.card = w by simp [S]] at z
    exact z
  have g (X) (hx : X ∈ S.powerset) (Y) (hy : Y ∈ S.powerset) :
      exp (t-2*v.c*w) * μ.pr (G X Y) ≤ v.weight w X * v.weight w Y := by
    by_cases e : ∃ x, G X Y x
    · obtain ⟨x,hw,ht,hd,ho⟩ := e
      rw [len] at hw
      have hh {Z : Finset ℕ} (h : Z ∈ S.powerset) : ∀ i ∈ Z, i < N :=
        fun i hi => (mem_Ico.mp (mem_powerset.mp h hi)).2.trans_le hw
      have pp : μ.pr (G X Y) ≤ p^X.card :=
        (μ.mono (fun _ a => a.2.2.2)).trans (pair_bound src v.pp (hh hx) (hh hy))
      exact (mul_le_mul_of_nonneg_left pp (exp_pos _).le).trans (v.charge ht hd ho.size)
    · rw [μ.pr_empty (G X Y) (fun x h => e ⟨x,h⟩),mul_zero]
      have := v.a0
      have := v.b0
      unfold weight; positivity
  apply le_of_mul_le_mul_left _ (exp_pos (t-2*v.c*w))
  have h₁ := μ.cover S.powerset (fun x => v.localBad t u w (A x))
    (fun X x => ∃ Y ∈ S.powerset, G X Y x) (by
      rintro x ⟨a,b,X,hx,Y,hy,h⟩
      exact ⟨X,hx,Y,hy,a,b,h⟩)
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
  rw [mul_sum]
  have z : exp (t-2*v.c*w)*exp (-t) = ∑ X ∈ S.powerset, v.weight w X * (v.a+v.b)^w := by
    rw [← sum_mul, ws, ← exp_add]
    have lw : (v.a+v.b)^w = exp (w * log (v.a+v.b)) := by
      rw [exp_nat_mul,exp_log (by linarith [v.a0,v.b0])]
    rw [lw,← exp_add]
    unfold c
    congr 1; ring
  rw [z]
  apply sum_le_sum
  intro X hx
  have h₂ := μ.cover S.powerset (fun x => ∃ Y ∈ S.powerset, G X Y x) (G X) (fun _ h => h)
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)
  rw [← ws,mul_sum,mul_sum]
  exact sum_le_sum (g X hx)

theorem tail (src : Source μ A N p) (len : ∀ x, (A x).len = N) (t : ℝ) :
    μ.pr (fun x => v.bad t (A x)) ≤ (N+1:ℝ)^2 * exp (-t) := by
  let S := range (N+1)
  refine (μ.cover S (fun x => v.bad t (A x))
    (fun u x => ∃ w ∈ S, v.localBad t u w (A x)) ?_).trans ?_
  · intro x h; unfold bad at h; rw [len x] at h; exact h
  · have eq : (N+1:ℝ)^2 * exp (-t) = ∑ _ ∈ S, ∑ _ ∈ S, exp (-t) := by
      simp [S]; ring
    rw [eq]
    apply sum_le_sum
    intro u _
    apply le_trans (μ.cover S _ (fun w x => v.localBad t u w (A x)) (fun _ h => h))
    exact sum_le_sum (fun w _ => v.local_tail src len t u w)

lemma good {t : ℝ} {a : Word α} (h : ¬v.bad t a) (ht : 0 ≤ t) (d : ℕ) :
    Narrow a (2*d) ⌊(t+4*v.r*d)/v.c⌋₊ := by
  intro u w hw X Y hx hy ho hc
  apply Nat.le_floor
  rw [le_div_iff₀ v.pos]
  by_cases e : v.Dense w X.card
  · have g : ¬t ≤ v.c*w := fun l =>
      h ⟨u,mem_range.mpr (by omega),w,mem_range.mpr (by omega),hw,l,X,
        mem_powerset.mpr hx,Y,mem_powerset.mpr hy,e,ho⟩
    nlinarith [mul_nonneg v.rp.le (Nat.cast_nonneg (α:=ℝ) d)]
  · unfold Dense at e
    have b : ((w-X.card : ℕ) : ℝ) ≤ 2*d := by exact_mod_cast (show w-X.card ≤ 2*d by omega)
    nlinarith [mul_le_mul_of_nonneg_left b v.rp.le]

end Rate
end
end Myers
