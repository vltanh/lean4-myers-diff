module

public import Myers.Product

/-! Section 6.1. An adaptive second input can make the second moment
arbitrarily larger than the squared mean even at the scale of the work. -/

@[expose] public section

namespace Myers.Mixture
open Finset
noncomputable section
variable {n m : ℕ}

abbrev Sample (n m : ℕ) := Fin m × (Fin n → Bool)

def law (n : ℕ) (hm : 0 < m) : Law (Sample n m) where
  mass x := (iid fair (Fin n)).mass x.2 / m
  pos x := div_nonneg ((iid fair _).pos x.2) (by positivity)
  total := by
    suffices h : (∑ x : Sample n m, (iid fair (Fin n)).mass x.2 / m) = 1 by
      rw [← h]
      exact hasSum_fintype _
    rw [Fintype.sum_prod_type]
    have t := (iid fair (Fin n)).total.tsum_eq
    rw [tsum_fintype] at t
    simp only [div_eq_mul_inv, ← sum_mul, t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (m : ℝ) ≠ 0 := by positivity
    field_simp

def bits (x : Fin n → Bool) : Word (Option Bool) :=
  ⟨n, fun j => some ((word id false x).get j)⟩

def first (x : Sample n m) := bits x.2
def blank (n : ℕ) : Word (Option Bool) := ⟨n, fun _ => none⟩
def second (hm : 0 < m) (x : Sample n m) :=
  if x.1 = ⟨0, hm⟩ then blank n else first x

lemma marginal (hm : 0 < m) (E : (Fin n → Bool) → Prop) :
    (law n hm).pr (fun x => E x.2) = (iid fair (Fin n)).pr E := by
  unfold Law.pr Law.avg
  rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  simp only [law, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem cap (n : ℕ) (hm : 0 < m) : AtomCap (law n hm) first n (1 / 2) := by
  intro i hi a b
  let E := fun x : Fin n → Bool => prefixKey bits i x = a
  change (law n hm).pr (fun x => E x.2 ∧ (bits x.2).get i = b) ≤
    (law n hm).pr (fun x => E x.2) * (1 / 2)
  rw [marginal hm (fun x => E x ∧ (bits x).get i = b), marginal hm E]
  cases b with
  | none =>
    rw [Law.pr_empty _ _ (fun x h => by cases h.2)]
    exact mul_nonneg (Law.nonneg _ _) (by norm_num)
  | some b =>
    simp only [bits, word, dite_eq_left hi, id_eq, Option.some.injEq]
    apply le_of_eq
    apply resample fair ⟨i, hi⟩ E (fun _ => b) _ (fun _ _ _ => rfl) _ (fun _ => rfl)
    intro x y e v
    change prefixKey bits i y = a
    rw [← v]
    funext j
    simp only [prefixKey, bits, word, dite_eq_left (j.isLt.trans hi), id_eq, Option.some.injEq]
    exact (e _ (by intro ne; have := congrArg Fin.val ne; simp at this; omega)).symm

lemma equal_D (a : Word (Option Bool)) : D a a = 0 := by
  let Q : Path a a a.len := {
    x := id, y := id
    sx := strictMono_id.strictMonoOn _
    sy := strictMono_id.strictMonoOn _
    hit := fun _ h => ⟨h, h, rfl⟩ }
  have := Q.opt
  unfold D del ins
  omega

lemma blank_D (x : Fin n → Bool) : D (bits x) (blank n) = 2 * n := by
  have z : L (bits x) (blank n) = 0 := by
    by_contra h
    let P : Path (bits x) (blank n) (L (bits x) (blank n)) :=
      (attain _ _ _ _).choose
    have e := (P.hit 0 (by omega)).2.2
    cases e
  unfold D del ins
  rw [z]
  simp [bits, blank, two_mul]

lemma moment (n : ℕ) (hm : 0 < m) (f : ℕ → ℝ) (h : f 0 = 0) :
    (law n hm).avg (fun x => f (D (first x) (second hm x))) = f (2 * n) / m := by
  unfold Law.avg
  rw [tsum_fintype, Fintype.sum_prod_type, sum_eq_single_of_mem (⟨0, hm⟩ : Fin m) (mem_univ _)]
  · have t := (iid fair (Fin n)).total.tsum_eq
    rw [tsum_fintype] at t
    simp only [second, ite_true, first, blank_D, law, div_eq_mul_inv, ← sum_mul, t]
    ring
  · intro i _ e
    simp [second, e, equal_D, h]

/-- **Section 6.1** (`sec:moments`). Changing the entire word with probability 1/m gives
E[D] = 2m and E[D²] = 4m³ at length m². -/
theorem separation (m : ℕ) (hm : 0 < m) :
    let μ := law (m^2) hm
    let B := second (n := m^2) hm
    AtomCap μ first (m^2) (1 / 2) ∧
    (∀ x, (first x).len = m^2 ∧ (B x).len = m^2) ∧
    μ.avg (fun x => (D (first x) (B x) : ℝ)) = 2 * m ∧
    secondMoment μ first B = 4 * (m : ℝ)^3 ∧ (m : ℝ)^3 ≤ meanWork μ first B := by
  intro μ B
  have h : (m : ℝ) ≠ 0 := by positivity
  have len (x : Sample (m^2) m) : (B x).len = m^2 := by
    unfold B second
    split <;> rfl
  have sq : secondMoment μ first B = 4 * (m : ℝ)^3 := by
    rw [show secondMoment μ first B = _ from moment (m^2) hm (fun d => (d : ℝ)^2) (by norm_num)]
    push_cast
    field_simp
    norm_num
  refine ⟨cap _ hm, fun x => ⟨rfl, len x⟩, ?_, sq, ?_⟩
  · apply (moment (m^2) hm (fun d => (d : ℝ)) (by simp)).trans
    push_cast
    field_simp
  · have l := (strengthened (cap (m^2) hm) (by norm_num) (by norm_num)
      (fun _ => rfl) len).1
    change 1 + ((m^2 : ℕ) : ℝ) + ((m^2 : ℕ) : ℝ) + secondMoment μ first B ≤
      4 * meanWork μ first B at l
    rw [sq] at l
    linarith [Nat.cast_nonneg (α := ℝ) (m^2)]

end
end Myers.Mixture
