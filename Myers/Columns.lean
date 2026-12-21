module

public import Myers.Product

/-! Independent matched columns and constraints on selected symbols. -/

@[expose] public section

namespace Myers.Columns
open Finset
noncomputable section
variable {ι α : Type} [Fintype ι] [Fintype α] [Inhabited α]
variable (w : Weights α)
def Free (j : ι) (E : (ι → α) → Prop) :=
  ∀ x y, Apart j x y → E x → E y

lemma force (j : ι) (E : (ι → α) → Prop) (v : α)
    (e : Free j E) :
    (iid w ι).pr (fun x => E x ∧ x j = v) = (iid w ι).pr E * w.q v :=
  resample w j E (fun _ => v) e (fun _ _ _ => rfl) _ (fun _ => rfl)

lemma both (i j : ι) (ne : i ≠ j) (E : (ι → α) → Prop)
    (ei : Free i E) (ej : Free j E) (v : α) :
    (iid w ι).pr (fun x => E x ∧ x i = v ∧ x j = v) =
    (iid w ι).pr E * (w.q v)^2 := by
  have f : Free j (fun x => E x ∧ x i = v) :=
    fun x y h a => ⟨ej x y h a.1, (h i ne).symm.trans a.2⟩
  simp_rw [← and_assoc]
  rw [force w _ _ v f, force w _ _ v ei]
  ring

lemma same (i j : ι) (ne : i ≠ j) (E : (ι → α) → Prop)
    (ei : Free i E) (ej : Free j E) :
    (iid w ι).pr (fun x => E x ∧ x i = x j) =
    (iid w ι).pr E * collision w := by
  classical
  have l := (iid w ι).fibers univ (fun x => x i) (fun x => E x ∧ x i = x j)
  simp only [mem_univ, true_and] at l
  rw [← l, collision, mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← both w i j ne E ei ej v]
  congr 1
  funext x
  apply propext
  grind

def clause (i j : ι) (opt : Option α) (x : ι → α) :=
  x i = x j ∧ ∀ a, opt = some a → x j = a

def factor (opt : Option α) := match opt with
  | none => collision w
  | some a => (w.q a)^2

lemma constrained (i j : ι) (ne : i ≠ j) (E : (ι → α) → Prop)
    (ei : Free i E) (ej : Free j E) (c : Option α) :
    (iid w ι).pr (fun x => E x ∧ clause i j c x) =
    (iid w ι).pr E * factor w c := by
  cases c with
  | none => simpa [factor, clause] using same w i j ne E ei ej
  | some a =>
    rw [factor, ← both w i j ne E ei ej a]
    congr 1
    funext x
    apply propext
    simp only [clause, Option.some.injEq]
    grind

def test (u v : ℕ → ι) (c : ℕ → Option α) (S : Finset ℕ) (x : ι → α) :=
  ∀ t ∈ S, clause (u t) (v t) (c t) x

omit [Fintype ι] [Fintype α] [Inhabited α] in
lemma test_free {u v : ℕ → ι} (c : ℕ → Option α) (S : Finset ℕ) {i : ι}
    (h : ∀ t ∈ S, u t ≠ i ∧ v t ≠ i) : Free i (test u v c S) := by
  intro x y eq a t ht
  unfold clause
  rw [← eq _ (h t ht).1, ← eq _ (h t ht).2]
  exact a t ht

lemma independent (u v : ℕ → ι) (c : ℕ → Option α) (S : Finset ℕ)
    (au : Set.InjOn u S) (av : Set.InjOn v S) (sep : ∀ i j, u i ≠ v j) :
    (iid w ι).pr (test u v c S) = ∏ i ∈ S, factor w (c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold test; simp [Law.all]
  | @insert i S h ih =>
    have a := mem_insert_self i S
    have b : ∀ t ∈ S, u t ≠ u i ∧ v t ≠ v i := by
      intro t ht
      have n : t ≠ i := fun e => h (e ▸ ht)
      exact ⟨fun eq => n (au (mem_insert_of_mem ht) a eq),
             fun eq => n (av (mem_insert_of_mem ht) a eq)⟩
    have eq : test u v c (insert i S) =
        fun x => test u v c S x ∧ clause (u i) (v i) (c i) x := by
      funext x
      simp [test, and_comm]
    have inc : (↑S : Set ℕ) ⊆ ↑(insert i S) := fun _ ht => mem_insert_of_mem ht
    rw [eq, constrained w _ _ (sep i i) _ (test_free c S (fun t ht =>
      ⟨(b t ht).1, (sep i t).symm⟩)) (test_free c S (fun t ht =>
      ⟨sep t i, (b t ht).2⟩)), ih (au.mono inc) (av.mono inc), prod_insert h, mul_comm]

end
end Myers.Columns
