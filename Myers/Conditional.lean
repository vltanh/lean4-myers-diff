import Myers.Deletion

/-! No universal collision-probability coefficient after conditioning
independent words on exact distance one. -/
namespace Myers.Conditioned
open Columns Finset
noncomputable section
variable {α : Type} [Fintype α] [Inhabited α] (w : Weights α) {n : ℕ}

def bonus (x : Ix n → α) := full x ∧ n < successes (a x) (b x)
def meanExcess (n : ℕ) :=
  (iid w (Ix n)).avg (fun x => mark (full x) *
    ((successes (a x) (b x) - L (a x) (b x) : ℕ) : ℝ)) / (iid w (Ix n)).pr full

lemma bonus_lower {u v : α} (ne : u ≠ v) (hn : 3 ≤ n) :
    ((n:ℝ)-1) * (collision w ^ (n-2) * w.q v ^ 2 * w.q u ^ 2 * w.q u) ≤
      (iid w (Ix n)).pr bonus := by
  let μ := iid w (Ix n)
  let S := range (n-1)
  have bound (r) (hr : r ∈ S) : (μ.pr (event n r u v)) ≤ μ.pr (fun x => start x = r ∧ bonus x) := by
    have l := mem_range.mp hr
    exact μ.mono fun _ h => extra ne (by omega) h
  have p := sum_le_sum bound
  rw [μ.fibers S start bonus] at p
  have e : (∑ r ∈ S, μ.pr (event n r u v)) =
      ((n:ℝ)-1) * (collision w ^ (n-2) * w.q v ^ 2 * w.q u ^ 2 * w.q u) := by
    have g : (S.card:ℝ) = (n:ℝ)-1 := by
      simp only [S,card_range,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    rw [← g,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro r hr
    have l := mem_range.mp hr
    exact event_prob w (by omega) _ _
  exact e.ge.trans (p.trans (μ.mono (fun _ h => h.2)))

omit [Inhabited α] in
lemma bonus_le (n : ℕ) :
    (iid w (Ix n)).pr bonus ≤
    (iid w (Ix n)).avg (fun x => mark (full x) *
      ((successes (a x) (b x) - L (a x) (b x) : ℕ) : ℝ)) := by
  classical
  unfold Law.pr Law.avg
  rw [tsum_fintype,tsum_fintype]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ ((iid w _).pos _)
  dsimp only
  by_cases h : bonus x
  · have f := h.1
    have l := h.2
    rw [show mark (bonus x) = 1 by simp [mark,h],show mark (full x) = 1 by simp [mark,f],one_mul]
    unfold full at f
    exact_mod_cast (show 1 ≤ successes (a x) (b x) - L (a x) (b x) by omega)
  · rw [show mark (bonus x) = 0 by simp [mark,h]]
    apply mul_nonneg _ (Nat.cast_nonneg _)
    unfold mark; split <;> norm_num

abbrev Letters (k : ℕ) := Bool ⊕ Fin (k*(k+2))

def heavy (k : ℕ) : Weights (Letters k) where
  q := Sum.elim (fun _ => 1/((k:ℝ)+2)) (fun _ => (1/((k:ℝ)+2))^2)
  pos := by intro x; cases x <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> positivity
  norm := by
    rw [Fintype.sum_sum_type]
    simp
    field_simp
    ring

lemma heavy_bounds (k : ℕ) :
    0 < collision (heavy k) ∧ collision (heavy k) ≤ 3*(1/((k:ℝ)+2))^2 := by
  unfold collision
  rw [Fintype.sum_sum_type]
  simp only [heavy, Sum.elim_inl,Sum.elim_inr,Fintype.card_bool,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  constructor
  · positivity
  · field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]

private lemma scale_bound (x p m : ℝ) (hx : 4 ≤ x) (hp : 0 < p)
    (pu : p ≤ 3*(1/x)^2) (hm : 3 ≤ m) :
    x*(3*p/(1-p)) * ((m+1)*p^2) ≤ 324*((m-1)*((1/x)^2*(1/x)^2*(1/x))) := by
  have x0 : 0 < x := by linarith
  have g : p ≤ 1/2 := by
    apply pu.trans
    field_simp
    nlinarith
  have rat : 3*p/(1-p) ≤ 18*(1/x)^2 := by
    apply le_trans (b:=6*p)
    · rw [div_le_iff₀ (by linarith : 0 < 1-p)]
      nlinarith
    · linarith
  calc
    _ ≤ x * (18*(1/x)^2) * ((m+1)*(3*(1/x)^2)^2) := by
      have z : 0 < 1-p := by linarith
      have mm : 0 < m := by linarith
      gcongr
    _ ≤ _ := by field_simp; linarith

/-- Let m = k+2. Two symbols have mass 1/m and m(m-2) have mass 1/m².
The ratio to 3p/(1-p) is at least m/324 for every n ≥ 3. We count
only one orientation of the distinguished letters. -/
theorem unbounded (k n : ℕ) (hk : 2 ≤ k) (hn : 3 ≤ n) :
    let w := heavy k
    let p := collision w
    0 < (iid w (Ix n)).pr full ∧ 0 < p ∧ p < 1 ∧
      ((k:ℝ)+2) * (3*p/(1-p)) ≤ 324*meanExcess w n := by
  letI : Inhabited (Letters k) := ⟨Sum.inl false⟩
  let w := heavy k
  let p := collision w
  let M := (k:ℝ)+2
  let μ := iid w (Ix n)
  have hm : 4 ≤ M := by
    unfold M
    have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hg : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pn : 0 < p := (heavy_bounds k).1
  have pu : p ≤ 3*(1/M)^2 := (heavy_bounds k).2
  have pl : p < 1 := by
    apply lt_of_le_of_lt pu
    have h : 0 < M := by linarith
    field_simp; nlinarith
  have bot : ((n:ℝ)-1) * (p^(n-2) * (1/M)^2 * (1/M)^2 * (1/M)) ≤ μ.pr bonus :=
    bonus_lower w (u:=Sum.inl true) (v:=Sum.inl false) (by simp) hn
  have den : 0 < μ.pr full := by
    have mh : 0 < M := by linarith
    have nh : 0 < (n:ℝ)-1 := by linarith
    exact lt_of_lt_of_le (by positivity) (bot.trans (μ.mono (fun _ a => a.1)))
  refine ⟨den,pn,pl,?_⟩
  change M * (3*p/(1-p)) ≤ 324*meanExcess w n
  unfold meanExcess
  rw [← mul_div_assoc (324:ℝ), le_div_iff₀ den]
  have j : 0 ≤ M * (3*p/(1-p)) := by
    have : 0 < M := by linarith
    have : 0 < 1-p := by linarith
    positivity
  apply le_trans (mul_le_mul_of_nonneg_left (full_upper w n) j)
  apply le_trans _ (mul_le_mul_of_nonneg_left (bot.trans (bonus_le w n)) (by norm_num : (0:ℝ) ≤ 324))
  have eq : collision w ^ n = p^(n-2) * p^2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
  rw [eq]
  have scaled := mul_le_mul_of_nonneg_left (scale_bound M p n hm pn pu hg)
    (pow_nonneg pn.le (n-2))
  linarith only [scaled]

end
end Myers.Conditioned
