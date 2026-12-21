module

public import Myers.Probability

/-! A single bad event depends only on the first word. Outside the event
the result is simultaneous in the entire second word. -/

@[expose] public section

namespace Myers
open Finset Real
noncomputable section
variable {Ω α : Type} {p : ℝ} {N M : ℕ} {μ : Law Ω} {A B : Ω → Word α}

lemma states_upper (a b : Word α) : states a b ≤ 2 + 3 * D a b ^ 2 := by
  have g : del a b ≤ D a b := Nat.le_add_right _ _
  have t := Nat.div_le_self (D a b * (D a b + 1)) 2
  have h : D a b ≤ D a b ^ 2 := Nat.le_self_pow (by decide) _
  unfold states; nlinarith

lemma lower (a b : Word α) :
    1 + a.len + b.len + D a b^2 ≤ 4 * work a b := by
  have l := llen a b
  have e : a.len + b.len = 2 * L a b + D a b := by unfold D del ins; omega
  have s := trace_lower a b
  have t : D a b * (D a b + 1) ≤ 2 * (D a b * (D a b + 1) / 2) + 1 := by omega
  unfold work states
  nlinarith

lemma crude (a b : Word α) : successes a b ≤ a.len + D a b * a.len := by
  have u : Narrow a (2 * D a b) a.len := by
    intro i w h; exact fun _ _ _ _ _ _ => by omega
  exact (search_bound u).trans (Nat.add_le_add_right ((llen a b).trans (min_le_left _ _)) _)

lemma logSq {x : ℝ} (h : 1 ≤ x) : (log x)^2 ≤ 4 * x := by
  have z : 0 < x := by linarith
  have s : 0 < √x := sqrt_pos_of_pos z
  have l : log x ≤ 2 * √x := by
    have := log_le_sub_one_of_pos s
    have e := log_mul s.ne' s.ne'
    rw [mul_self_sqrt z.le] at e
    linarith
  nlinarith [sq_sqrt z.le, log_nonneg h]

namespace Rate
variable (v : Rate p)

theorem simultaneous (src : Source μ A N p) (len : ∀ x, (A x).len = N)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.pr (fun x => ∃ b : Word α,
      (L (A x) b : ℝ) + D (A x) b * ((t + 4 * v.r * D (A x) b) / v.c) <
      successes (A x) b) ≤ (N + 1 : ℝ)^2 * exp (-t) := by
  apply le_trans _ (v.tail src len t)
  apply μ.mono
  rintro x ⟨b, h⟩
  by_contra g
  have s := search_bound (B := b) (v.good g ht (D (A x) b))
  have := v.rp
  have := v.pos
  have e := Nat.floor_le (show 0 ≤ (t + 4 * v.r * D (A x) b) / v.c by positivity)
  apply not_le.mpr h
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr s)
  push_cast
  gcongr

def K := 6 + (130 + 4 * v.r) / v.c

lemma K_ge : 6 ≤ v.K := by
  unfold K
  have := v.rp
  have := v.pos
  exact le_add_of_nonneg_right (by positivity)

/-- A pointwise majorant, valid even when the distance is chosen adaptively. -/
lemma point (a b : Word α) :
    (work a b : ℝ) ≤
      v.K * (1 + (a.len : ℝ) + b.len + (D a b : ℝ)^2) +
      (a.len : ℝ)^2 * mark (v.bad (4 * log (a.len + 2)) a) := by
  have su : (states a b : ℝ) ≤ 2 + 3 * (D a b : ℝ)^2 := by exact_mod_cast states_upper a b
  have l : (L a b : ℝ) ≤ (a.len : ℝ) := by exact_mod_cast (llen a b).trans (min_le_left _ _)
  have k := v.K_ge
  have n : 0 ≤ (a.len : ℝ) := by positivity
  have m : 0 ≤ (b.len : ℝ) := by positivity
  have d := sq_nonneg (D a b : ℝ)
  unfold work
  rw [Nat.cast_add]
  by_cases h : v.bad (4 * log (a.len + 2)) a
  · rw [show mark (v.bad (4 * log (a.len + 2)) a) = 1 by simp [mark, h]]
    have sc : (successes a b : ℝ) ≤ a.len + (D a b : ℝ) * a.len := by exact_mod_cast crude a b
    have g := mul_le_mul_of_nonneg_right k
      (show 0 ≤ 1 + (a.len : ℝ) + b.len + (D a b : ℝ)^2 by positivity)
    nlinarith [sq_nonneg ((D a b : ℝ) - a.len)]
  · rw [show mark (v.bad (4 * log (a.len + 2)) a) = 0 by simp [mark, h], mul_zero, add_zero]
    have t : 0 ≤ 4 * log ((a.len : ℝ) + 2) := mul_nonneg (by norm_num) (log_nonneg (by linarith))
    have := v.rp
    have := v.pos
    have sb := search_bound (B := b) (v.good h t (D a b))
    have bnd : (successes a b : ℝ) ≤ L a b +
        (D a b : ℝ) * ((4 * log (a.len + 2) + 4 * v.r * D a b) / v.c) := by
      apply le_trans (Nat.cast_le (α := ℝ) |>.mpr sb)
      push_cast
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity))
    apply (add_le_add su bnd).trans
    have q := logSq (x := (a.len : ℝ) + 2) (by linarith)
    have h1 : (D a b : ℝ) * (4 * log (a.len + 2) + 4 * v.r * D a b) ≤
        (130 + 4 * v.r) * (1 + (a.len : ℝ) + b.len + (D a b : ℝ)^2) := by
      nlinarith [sq_nonneg ((D a b : ℝ) - 4 * log (a.len + 2)), v.rp,
        mul_nonneg v.rp.le m, mul_nonneg v.rp.le n]
    unfold K
    rw [add_mul, div_mul_eq_mul_div, ← mul_div_assoc]
    have e := div_le_div_of_nonneg_right h1 v.pos.le
    linarith

lemma rare (src : Source μ A N p) (len : ∀ x, (A x).len = N) :
    (N : ℝ)^2 * μ.pr (fun x => v.bad (4 * log (N + 2)) (A x)) ≤ 1 := by
  apply le_trans (mul_le_mul_of_nonneg_left (v.tail src len _) (sq_nonneg _))
  rw [exp_neg, show exp (4 * log ((N : ℝ) + 2)) = ((N : ℝ) + 2)^4 by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, exp_natCast_mul, exp_log (by positivity)]]
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h : (N : ℝ)^2 * (N + 1)^2 ≤ ((N : ℝ) + 2)^2 * (N + 2)^2 := by gcongr <;> linarith
  linarith

end Rate
end
end Myers
namespace Myers
open Real
noncomputable section
variable {Ω α : Type} {p : ℝ} {N M : ℕ} {μ : Law Ω} {A B : Ω → Word α}

private lemma work_sum (μ : Law Ω) (n : ∀ x, (A x).len = N) (m : ∀ x, (B x).len = M) :
    HasSum (fun x => μ.mass x * (work (A x) (B x) : ℝ)) (meanWork μ A B) := by
  apply Summable.hasSum
  apply μ.finite_avg (C := ((2 + 3 * (N + M)^2 + N + (N + M) * N : ℕ) : ℝ))
  intro x
  refine ⟨by positivity, ?_⟩
  apply Nat.cast_le.mpr
  have d : D (A x) (B x) ≤ N + M := by unfold D ins del; rw [n, m]; omega
  have g := Nat.add_le_add (states_upper (A x) (B x)) (crude (A x) (B x))
  rw [n] at g
  apply g.trans
  rw [← Nat.add_assoc]
  gcongr

private lemma sq_sum (μ : Law Ω) (n : ∀ x, (A x).len = N) (m : ∀ x, (B x).len = M) :
    HasSum (fun x => μ.mass x * (D (A x) (B x) : ℝ)^2) (secondMoment μ A B) := by
  apply Summable.hasSum
  apply μ.finite_avg (C := ((N + M : ℕ) : ℝ)^2)
  intro x
  have d : D (A x) (B x) ≤ N + M := by unfold D ins del; rw [n, m]; omega
  exact ⟨sq_nonneg _, pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr d) 2⟩

/-- **Theorem 1.1** (`thm:main`). The proof fixes a threshold and bounds work
pointwise on the exceptional event. -/
theorem strengthened (cap : AtomCap μ A N p) (hp : 0 ≤ p) (lt : p < 1)
    (n : ∀ x, (A x).len = N) (m : ∀ x, (B x).len = M) :
    1 + (N : ℝ) + M + secondMoment μ A B ≤ 4 * meanWork μ A B ∧
    meanWork μ A B ≤ ((rate hp lt).K + 1) * (1 + (N : ℝ) + M + secondMoment μ A B) := by
  let v := rate hp lt
  let bad := fun x => v.bad (4 * log (N + 2)) (A x)
  have w := work_sum μ n m
  have d := sq_sum μ n m
  have base := (μ.total.mul_right (1 + (N : ℝ) + M)).add d
  rw [one_mul] at base
  constructor
  · rw [mul_comm 4]
    refine hasSum_le ?_ base (w.mul_right 4)
    intro x
    have l := lower (A x) (B x)
    rw [n, m] at l
    have g : 1 + (N : ℝ) + M + (D (A x) (B x) : ℝ)^2 ≤ 4 * (work (A x) (B x) : ℝ) := by exact_mod_cast l
    nlinarith only [mul_le_mul_of_nonneg_left g (μ.pos x)]
  · have ev : HasSum (fun x => μ.mass x * mark (bad x)) (μ.pr bad) := (μ.marks bad).hasSum
    apply le_trans (b := v.K * (1 + (N : ℝ) + M + secondMoment μ A B) + (N : ℝ)^2 * μ.pr bad)
    · refine hasSum_le ?_ w ((base.mul_left v.K).add (ev.mul_left ((N : ℝ)^2)))
      intro x
      have l := v.point (A x) (B x)
      rw [n, m] at l
      dsimp [bad]
      nlinarith only [mul_le_mul_of_nonneg_left l (μ.pos x)]
    · have nn : 0 ≤ secondMoment μ A B :=
        d.nonneg (fun x => mul_nonneg (μ.pos x) (sq_nonneg _))
      have s : (N : ℝ)^2 * μ.pr bad ≤ 1 := v.rare (cap.source hp) n
      change _ ≤ (v.K + 1) * _
      linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) M]

/-- **Theorem 1.1** (`thm:main`). The exceptional event covers every opponent at a common threshold. -/
theorem one_random_input (cap : AtomCap μ A N p) (hp : 0 ≤ p) (lt : p < 1)
    (n : ∀ x, (A x).len = N) (t : ℝ) (ht : 0 ≤ t) :
    μ.pr (fun x => ∃ b : Word α,
      (L (A x) b : ℝ) + D (A x) b * ((t + 4 * (rate hp lt).r * D (A x) b) / (rate hp lt).c) <
      successes (A x) b) ≤ (N + 1 : ℝ)^2 * exp (-t) :=
  (rate hp lt).simultaneous (cap.source hp) n t ht

end
end Myers
