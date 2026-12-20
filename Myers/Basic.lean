import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Zero-based match ranks and the furthest-reaching recurrence. Coordinates
outside a word never match. Unused edit budget may be spent past the grid. -/
namespace Myers
open Finset

structure Word (α : Type) where
  len : ℕ
  get : ℕ → α

variable {α : Type} {A B : Word α} {k i j r s : ℕ}

def Hit (A B : Word α) (x y : ℕ) : Prop :=
  x < A.len ∧ y < B.len ∧ A.get x = B.get y

structure Path (A B : Word α) (k : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  sx : StrictMonoOn x (range k : Finset ℕ)
  sy : StrictMonoOn y (range k : Finset ℕ)
  hit : ∀ r, r < k → Hit A B (x r) (y r)

lemma advance {f : ℕ → ℕ} (h : StrictMonoOn f (range k : Finset ℕ))
    (a : r ≤ s) (b : s < k) : f r + s ≤ f s + r := by
  induction s with
  | zero => have := Nat.eq_zero_of_le_zero a; subst r; omega
  | succ s ih =>
    by_cases e : r = s+1
    · subst r; omega
    have h' := ih (by omega) (by omega)
    have t := h (show s ∈ (range k : Finset ℕ) from mem_range.mpr (by omega))
      (show s+1 ∈ (range k : Finset ℕ) from mem_range.mpr b) (by omega)
    omega

lemma rank_le {f : ℕ → ℕ} (h : StrictMonoOn f (range k : Finset ℕ))
    (b : s < k) : s ≤ f s := by
  have := advance h (Nat.zero_le s) b
  omega

def Path.fits (P : Path A B k) (i j : ℕ) : Prop :=
  ∀ r, r < k → P.x r ≤ r+i ∧ P.y r ≤ r+j

lemma Path.size (P : Path A B k) : k ≤ min A.len B.len := by
  by_cases h : k = 0
  · omega
  have b : k-1 < k := by omega
  obtain ⟨hx,hy,_⟩ := P.hit _ b
  have := rank_le P.sx b
  have := rank_le P.sy b
  omega

def Path.cut (P : Path A B k) (h : s ≤ k) : Path A B s where
  x := P.x
  y := P.y
  sx := fun _ ha _ hb lt => P.sx (range_mono h ha) (range_mono h hb) lt
  sy := fun _ ha _ hb lt => P.sy (range_mono h ha) (range_mono h hb) lt
  hit r hr := P.hit r (by omega)

lemma Path.budget (P : Path A B k) (h : s < k)
    (hx : P.x s ≤ s+i) (hy : P.y s ≤ s+j) : (P.cut (Nat.succ_le_of_lt h)).fits i j := by
  intro t ht
  have := advance P.sx (show t ≤ s by omega) h
  have := advance P.sy (show t ≤ s by omega) h
  change P.x t ≤ _ ∧ P.y t ≤ _
  omega

def feasible (A B : Word α) (i j k : ℕ) := ∃ P : Path A B k, P.fits i j

open Classical in
noncomputable def F (A B : Word α) (i j : ℕ) :=
  Nat.findGreatest (feasible A B i j) (min A.len B.len)

lemma attain (A B : Word α) (i j : ℕ) : feasible A B i j (F A B i j) := by
  classical
  have h : feasible A B i j 0 := by
    refine ⟨⟨id,id,strictMono_id.strictMonoOn _,strictMono_id.strictMonoOn _,?_⟩,?_⟩
    · intro r hr; omega
    · intro r hr; omega
  exact Nat.findGreatest_spec (Nat.zero_le _) h

lemma Path.leF (P : Path A B k) (h : P.fits i j) : k ≤ F A B i j := by
  classical
  exact Nat.le_findGreatest P.size (show feasible A B i j k from ⟨P,h⟩)

lemma monoF {i' j' : ℕ} (h : i ≤ i') (g : j ≤ j') : F A B i j ≤ F A B i' j' := by
  obtain ⟨P,p⟩ := attain A B i j
  apply P.leF
  intro r hr
  obtain ⟨x,y⟩ := p r hr
  omega

noncomputable def L (A B : Word α) := F A B A.len B.len

lemma Path.opt (P : Path A B k) : k ≤ L A B := by
  apply P.leF
  intro r hr
  obtain ⟨x,y,_⟩ := P.hit r hr
  omega

lemma fle (A B : Word α) (i j : ℕ) : F A B i j ≤ L A B :=
  (attain A B i j).choose.opt

lemma llen (A B : Word α) : L A B ≤ min A.len B.len :=
  (attain A B A.len B.len).choose.size

noncomputable def del (A B : Word α) := A.len - L A B
noncomputable def ins (A B : Word α) := B.len - L A B
noncomputable def D (A B : Word α) := del A B + ins A B

lemma optimal_fits (P : Path A B (L A B)) : P.fits (del A B) (ins A B) := by
  intro r h
  have b : L A B - 1 < L A B := by omega
  obtain ⟨x,y,_⟩ := P.hit _ b
  have := advance P.sx (show r ≤ L A B - 1 by omega) b
  have := advance P.sy (show r ≤ L A B - 1 by omega) b
  unfold del ins
  omega

lemma stop (A B : Word α) (i j : ℕ) :
    (A.len ≤ i+F A B i j ∧ B.len ≤ j+F A B i j) ↔ del A B ≤ i ∧ ins A B ≤ j := by
  constructor
  · have := fle A B i j
    unfold del ins; omega
  · rintro ⟨h,g⟩
    have P : Path A B (L A B) := (attain A B A.len B.len).choose
    have : L A B ≤ F A B i j := (P.leF (optimal_fits P)).trans (monoF h g)
    unfold del ins at *
    omega

noncomputable def U (A B : Word α) (i j : ℕ) :=
  max (if i = 0 then 0 else F A B (i-1) j)
      (if j = 0 then 0 else F A B i (j-1))

noncomputable def snake (A B : Word α) (i j : ℕ) := F A B i j - U A B i j

lemma ule (A B : Word α) (i j : ℕ) : U A B i j ≤ F A B i j := by
  have h : F A B (i-1) j ≤ F A B i j := monoF (by omega) le_rfl
  have g : F A B i (j-1) ≤ F A B i j := monoF le_rfl (by omega)
  unfold U; split_ifs <;> omega

lemma ux (A B : Word α) (i j : ℕ) : F A B i j ≤ U A B (i+1) j := by
  simp [U]
lemma uy (A B : Word α) (i j : ℕ) : F A B i j ≤ U A B i (j+1) := by
  simp [U]

/-- Every rank between the inherited and final value is actually compared. -/
lemma greedy_hit (lo : U A B i j ≤ r) (hi : r < F A B i j) :
    Hit A B (r+i) (r+j) := by
  obtain ⟨P,p⟩ := attain A B i j
  obtain ⟨x,y⟩ := p r hi
  have eqx : P.x r = r+i := by
    have := rank_le P.sx hi
    by_contra h
    have g := (P.cut (Nat.succ_le_of_lt hi)).leF
      (P.budget hi (show P.x r ≤ r+(i-1) by omega) y)
    unfold U at lo
    split_ifs at lo <;> omega
  have eqy : P.y r = r+j := by
    have := rank_le P.sy hi
    by_contra h
    have g := (P.cut (Nat.succ_le_of_lt hi)).leF
      (P.budget hi x (show P.y r ≤ r+(j-1) by omega))
    unfold U at lo
    split_ifs at lo <;> omega
  rw [← eqx, ← eqy]
  exact P.hit r hi

lemma extend_mono {f : ℕ → ℕ} (h : StrictMonoOn f (range k : Finset ℕ))
    (b : ∀ r, r < k → f r ≤ r+i) :
    StrictMonoOn (fun r => if r < k then f r else k+i) (range (k+1) : Finset ℕ) := by
  intro r hr s hs hrs
  simp only [mem_coe,mem_range] at hr hs
  dsimp
  have br := b r (by omega)
  split_ifs with h1 h2
  · exact h (mem_range.mpr h1) (mem_range.mpr h2) hrs
  all_goals omega

lemma can_extend (p : feasible A B i j k) (h : Hit A B (k+i) (k+j)) :
    k < F A B i j := by
  obtain ⟨P,b⟩ := p
  let Q : Path A B (k+1) := {
    x := fun r => if r < k then P.x r else k+i
    y := fun r => if r < k then P.y r else k+j
    sx := extend_mono P.sx (fun r h => (b r h).1)
    sy := extend_mono P.sy (fun r h => (b r h).2)
    hit := by
      intro r hr
      split
      · exact P.hit _ (by omega)
      · exact h }
  apply Q.leF
  intro r hr
  dsimp [Q]
  split
  · exact b r (by omega)
  · omega

lemma greedy_end (A B : Word α) (i j : ℕ) :
    ¬ Hit A B (F A B i j+i) (F A B i j+j) := by
  intro h
  exact lt_irrefl _ (can_extend (attain A B i j) h)

end Myers
