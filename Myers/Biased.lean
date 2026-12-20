import Myers.Theorem
import Myers.Examples

/-! The finite biased counterexample, with both deletion sites averaged uniformly. -/
namespace Myers
open Finset
open scoped Classical
noncomputable section
variable {Ω : Type} (μ : Law Ω)

lemma Law.disjoint_add (E G : Ω → Prop) (h : ∀ x, E x → ¬G x) :
    μ.pr (fun x => E x ∨ G x) = μ.pr E + μ.pr G := by
  unfold Law.pr Law.avg
  rw [← (μ.marks E).tsum_add (μ.marks G)]
  apply tsum_congr
  intro x
  by_cases a : E x
  · simp [mark,a,h x a]
  · simp [mark,a]

lemma Law.all : μ.pr (fun _ => True) = 1 := by simp [Law.pr,mark,μ.const_avg]

lemma Law.compl (E : Ω → Prop) : μ.pr (fun x => ¬ E x) = 1 - μ.pr E := by
  have h := μ.disjoint_add E (fun x => ¬ E x) (fun _ e a => a e)
  simp only [Classical.em,μ.all] at h
  linarith

lemma Law.tail_sum (f : Ω → ℕ) (n : ℕ) (h : ∀ x, f x ≤ n) :
    μ.avg (fun x => (f x : ℝ)) = ∑ i ∈ range n, μ.pr (fun x => i < f x) := by
  unfold Law.pr Law.avg
  rw [← Summable.tsum_finsetSum (f:=fun i x => μ.mass x * mark (i < f x))
    (s:=range n) (fun i _ => μ.marks _)]
  apply tsum_congr
  intro x
  rw [← mul_sum]
  congr 1
  have m (i : ℕ) : mark (i < f x) = if i < f x then (1:ℝ) else 0 := by
    by_cases e : i < f x <;> simp [mark,e]
  simp_rw [m]
  rw [← sum_filter (p:=fun i => i < f x) (f:=fun _ => (1:ℝ))]
  have eq : (range n).filter (fun i => i < f x) = range (f x) := by
    ext t; simp; have := h x; omega
  simp [eq]

def bitWeight (b : Bool) : ℝ := if b then 3/4 else 1/4
def moment (k : ℕ) := bitWeight true ^ k + bitWeight false ^ k

/-- Sequential form of independent biased bits. -/
def Biased (A : Ω → Word Bool) (n : ℕ) :=
  ∀ j : ℕ, j < n → ∀ b : Bool, ∀ E : Ω → Prop, Past A j E →
    μ.pr (fun x => E x ∧ (A x).get j = b) = μ.pr E * bitWeight b

variable {μ} {A : Ω → Word Bool} {n : ℕ}

def block (a : Word Bool) (j k : ℕ) (b : Bool) :=
  ∀ t, t < k → a.get (j+t) = b

lemma block_prob (h : Biased μ A n) {E : Ω → Prop} {j k : ℕ} (past : Past A j E)
    (fit : j+k ≤ n) (b : Bool) :
    μ.pr (fun x => E x ∧ block (A x) j k b) = μ.pr E * bitWeight b ^ k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    have eq : (fun x => E x ∧ block (A x) j (k+1) b) =
        (fun x => (E x ∧ block (A x) j k b) ∧ (A x).get (j+k) = b) := by
      funext x; apply propext
      constructor
      · exact fun e => ⟨⟨e.1,fun t ht => e.2 _ (by omega)⟩,e.2 _ (by omega)⟩
      · rintro ⟨⟨a,c⟩,d⟩
        refine ⟨a,?_⟩
        intro t ht
        by_cases v : t = k
        · subst t; exact d
        · exact c t (by omega)
    have hp : Past A (j+k) (fun x => E x ∧ block (A x) j k b) := by
      rintro x y e ⟨a,c⟩
      refine ⟨past x y (fun l hl => e l (by omega)) a,?_⟩
      intro t ht
      exact (e _ (by omega)).symm.trans (c t ht)
    rw [eq,h _ (by omega) _ _ hp,ih (by omega),pow_succ,mul_assoc]

lemma flat_prob (h : Biased μ A n) {E : Ω → Prop} {j k : ℕ} (past : Past A j E)
    (fit : j+k < n) :
    μ.pr (fun x => E x ∧ Flat (A x) j k) = μ.pr E * moment (k+1) := by
  have eq : (fun x => E x ∧ Flat (A x) j k) =
      (fun x => (E x ∧ block (A x) j (k+1) true) ∨ (E x ∧ block (A x) j (k+1) false)) := by
    funext x; apply propext
    constructor
    · rintro ⟨a,c⟩
      cases e : (A x).get j with
      | true => exact Or.inl ⟨a,fun t ht => (c t (by omega)).trans e⟩
      | false => exact Or.inr ⟨a,fun t ht => (c t (by omega)).trans e⟩
    · rintro (⟨a,c⟩|⟨a,c⟩) <;>
        exact ⟨a,fun t ht => (c t (by omega)).trans (c 0 (by omega)).symm⟩
  rw [eq,μ.disjoint_add,block_prob h past (by omega),block_prob h past (by omega)]
  · unfold moment; ring
  · rintro x ⟨_,c⟩ ⟨_,e⟩
    have t := (c 0 (by omega)).symm.trans (e 0 (by omega))
    contradiction

def gain := ∑ t ∈ range 8, (1-moment 12) * moment (t+2)

def meanOff (μ : Law Ω) (A : Ω → Word Bool) (i j : ℕ) :=
  μ.avg fun x => (off (A x) i j : ℝ)

lemma mean_nonneg (μ : Law Ω) (A : Ω → Word Bool) (i j : ℕ) : 0 ≤ meanOff μ A i j :=
  tsum_nonneg (fun x => mul_nonneg (μ.pos x) (Nat.cast_nonneg _))

lemma good_gap (h : Biased μ A n) (len : ∀ x, (A x).len = n)
    {i j : ℕ} (space : i+12 ≤ j) (fit : j+8 < n) : gain ≤ meanOff μ A i j := by
  let E := fun x => ¬Flat (A x) i 11
  have e : μ.pr E = 1-moment 12 := by
    have a := flat_prob h (E:=fun _ => True) (j:=i) (k:=11)
      (fun _ _ _ _ => trivial) (by omega)
    simp only [true_and,μ.all,one_mul] at a
    unfold E
    rw [μ.compl,a]
  have past : Past A j E := by
    intro x y eq g c
    apply g
    intro t ht
    exact (eq _ (by omega)).trans ((c t ht).trans (eq i (by omega)).symm)
  unfold meanOff gain
  rw [μ.tail_sum (fun x => off (A x) i j) n
    (fun x => (off_le _ _ _).trans (len x).le)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show 8 ≤ n by omega))
    (fun _ _ _ => μ.nonneg _))
  apply sum_le_sum
  intro t ht
  have t8 := mem_range.mp ht
  have b := flat_prob h (k:=t+1) past (by omega)
  rw [e] at b
  rw [← b]
  apply μ.mono
  intro x hx
  exact two_deletions space (by rw [len]; omega) hx.1 hx.2

def biasedMean (μ : Law Ω) (A : Ω → Word Bool) (n : ℕ) :=
  (∑ j ∈ range n, ∑ i ∈ range j, meanOff μ A i j) / n.choose 2

lemma tri_sum (n : ℕ) (g : ℝ) :
    (∑ j ∈ range n, ∑ _ ∈ range j, g) = (n:ℝ)*((n:ℝ)-1)/2 * g := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; simp; ring

lemma choose_two_real (m : ℕ) :
    (m.choose 2 : ℝ) = (m:ℝ) * ((m:ℝ)-1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,ih,Nat.cast_succ]
    ring

/-- The same eight tails witness a uniform gap at every length from 256 on. -/
theorem biased_counterexample (h : Biased μ A n) (len : ∀ x, (A x).len = n)
    (hn : 256 ≤ n) :
    (5:ℝ)/3 < 17489/10000 ∧ 17489/10000 < biasedMean μ A n := by
  refine ⟨by norm_num,?_⟩
  have low : (∑ j ∈ range (n-19), ∑ _ ∈ range j, gain) ≤
      (∑ j ∈ range n, ∑ i ∈ range j, meanOff μ A i j) := by
    conv_rhs => rw [show n = 11+(n-11) by omega, sum_range_add]
    apply le_trans _ (le_add_of_nonneg_left (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => mean_nonneg _ _ _ _))))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show n-19 ≤ n-11 by omega))
      (fun _ _ _ => sum_nonneg (fun _ _ => mean_nonneg _ _ _ _)))
    apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show j ≤ 11+j by omega))
      (fun _ _ _ => mean_nonneg _ _ _ _))
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    exact good_gap h len (by omega) (by omega)
  unfold biasedMean
  rw [choose_two_real]
  rw [tri_sum,Nat.cast_sub (show 19 ≤ n by omega)] at low
  have h256 : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) * ((n:ℝ)-1) / 2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  apply (lt_div_iff₀ hpos).mpr
  apply lt_of_lt_of_le _ low
  norm_num [gain,sum_range_succ,moment,bitWeight]
  nlinarith only [h256,sq_nonneg ((n:ℝ)-256)]

end
end Myers
