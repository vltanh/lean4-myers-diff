module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Words, the unpruned search, and the distributions used in the comparison. -/

@[expose] public section

namespace Myers
open Finset Real
noncomputable section

structure Word (α : Type) where
  len : ℕ
  get : ℕ → α

variable {α Ω : Type} {A B : Word α} {k : ℕ}

def Hit (A B : Word α) (x y : ℕ) : Prop :=
  x < A.len ∧ y < B.len ∧ A.get x = B.get y

structure Path (A B : Word α) (k : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  sx : StrictMonoOn x (range k : Finset ℕ)
  sy : StrictMonoOn y (range k : Finset ℕ)
  hit : ∀ r, r < k → Hit A B (x r) (y r)

def Path.fits (P : Path A B k) (i j : ℕ) : Prop :=
  ∀ r, r < k → P.x r ≤ r + i ∧ P.y r ≤ r + j

def feasible (A B : Word α) (i j k : ℕ) := ∃ P : Path A B k, P.fits i j
open Classical in
/-- Largest feasible match count for the deletion and insertion budgets. -/
def F (A B : Word α) (i j : ℕ) :=
  Nat.findGreatest (feasible A B i j) (min A.len B.len)

def L (A B : Word α) := F A B A.len B.len
def del (A B : Word α) := A.len - L A B
def ins (A B : Word α) := B.len - L A B
def D (A B : Word α) := del A B + ins A B
def U (A B : Word α) (i j : ℕ) :=
  max (if i = 0 then 0 else F A B (i - 1) j)
      (if j = 0 then 0 else F A B i (j - 1))

def snake (A B : Word α) (i j : ℕ) := F A B i j - U A B i j

def layer (A B : Word α) (i j d a : ℕ) :=
  ∑ t ∈ range a, snake A B (i + t) (j + (d - t))

def tri (A B : Word α) (i j n : ℕ) :=
  ∑ d ∈ range n, layer A B i j d (d + 1)

def successes (A B : Word α) :=
  tri A B 0 0 (D A B) + layer A B 0 0 (D A B) (del A B + 1)

def states (A B : Word α) :=
  D A B * (D A B + 1) / 2 + del A B + 1

/-- Unit cost per visited state and per successful comparison. -/
def work (A B : Word α) := states A B + successes A B

/-- Images of the increasing index lists of a fixed-point-free self-matching. -/
def Ordered (a : ℕ → α) (X Y : Finset ℕ) : Prop :=
  ∃ (T : Finset ℕ) (f g : ℕ → ℕ), StrictMonoOn f T ∧ StrictMonoOn g T ∧
    X = T.image f ∧ Y = T.image g ∧
    ∀ t ∈ T, f t ≠ g t ∧ a (f t) = a (g t)

/-- Every witness losing at most h positions has width at most z. -/
def Narrow (A : Word α) (h z : ℕ) : Prop :=
  ∀ u w : ℕ, u + w ≤ A.len → ∀ X Y : Finset ℕ, X ⊆ Ico u (u + w) →
    Y ⊆ Ico u (u + w) → Ordered A.get X Y → w ≤ X.card + h → w ≤ z

/-- Least upper bound on interval widths with at most h omissions per copy. -/
def H (A : Word α) (h : ℕ) := sInf {z : ℕ | Narrow A h z}

structure Law (Ω : Type) where
  mass : Ω → ℝ
  pos : ∀ x, 0 ≤ mass x
  total : HasSum mass 1

open Classical in
def mark (P : Prop) : ℝ := if P then 1 else 0

namespace Law
variable (μ : Law Ω)
def avg (f : Ω → ℝ) := ∑' x, μ.mass x * f x
def pr (E : Ω → Prop) := μ.avg (fun x => mark (E x))
end Law

variable (μ : Law Ω)
def prefixKey (A : Ω → Word α) (i : ℕ) (x : Ω) (j : Fin i) := (A x).get j.val
/-- The paper's conditional atom hypothesis (also at zero-mass prefixes). -/
def AtomCap (A : Ω → Word α) (N : ℕ) (p : ℝ) :=
  ∀ i : ℕ, i < N → ∀ (a : Fin i → α) (b : α),
    μ.pr (fun x => prefixKey A i x = a ∧ (A x).get i = b) ≤
    μ.pr (fun x => prefixKey A i x = a) * p

def meanWork (μ : Law Ω) (A B : Ω → Word α) : ℝ :=
  μ.avg (fun x => (work (A x) (B x) : ℝ))

def secondMoment (μ : Law Ω) (A B : Ω → Word α) : ℝ :=
  μ.avg (fun x => (D (A x) (B x) : ℝ)^2)

def gapCost (p : ℝ) := -Real.log ((1 - √p) / 2)
def decay (p : ℝ) := -Real.log (√p + (1 - √p) / 2)

structure Weights (α : Type) [Fintype α] where
  q : α → ℝ
  pos : ∀ x, 0 ≤ q x
  norm : ∑ x, q x = 1

variable {ι : Type} [Fintype α]
open Classical in
def iid (w : Weights α) (ι : Type) [Fintype ι] : Law (ι → α) where
  mass x := ∏ i, w.q (x i)
  pos x := prod_nonneg (fun i _ => w.pos _)
  total := by
    have h := Fintype.prod_sum (κ := fun _ : ι => α) (fun _ i => w.q i)
    simp only [w.norm, prod_const_one] at h
    rw [h]
    exact hasSum_fintype _

def word {n : ℕ} (id : Fin n → ι) (fallback : α) (x : ι → α) : Word α where
  len := n
  get i := if h : i < n then x (id ⟨i, h⟩) else fallback

def Columns.collision (w : Weights α) := ∑ a, (w.q a)^2

def unary (n : ℕ) : Word Bool := ⟨n, fun _ => false⟩
/-- Indices in the first word of the planted letters after deleting i and j. -/
def kept (i j r : ℕ) := if r < i then r else if r + 1 < j then r + 1 else r + 2

def dropTwo (a : Word Bool) (i j : ℕ) : Word Bool :=
  ⟨a.len - 2, fun r => a.get (kept i j r)⟩

/-- Count exactly the off-alignment successes in state (1,0). -/
def off (a : Word Bool) (i j : ℕ) :=
  let b := dropTwo a i j
  ((Ico (U a b 1 0) (F a b 1 0)).filter (fun r => kept i j r ≠ r + 1)).card

def bitWeight (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4
def bias : Weights Bool := ⟨bitWeight, by intro b; cases b <;> norm_num [bitWeight],
  by norm_num [Fintype.sum_bool, bitWeight]⟩

def fair : Weights Bool := ⟨fun _ => 1 / 2, by intro; norm_num, by norm_num [Fintype.sum_bool]⟩

def meanOff (μ : Law Ω) (A : Ω → Word Bool) (i j : ℕ) :=
  μ.avg fun x => (off (A x) i j : ℝ)

def biasedMean (μ : Law Ω) (A : Ω → Word Bool) (n : ℕ) :=
  (∑ j ∈ range n, ∑ i ∈ range j, meanOff μ A i j) / n.choose 2

namespace Conditioned
variable {n : ℕ}

abbrev Ix (n : ℕ) := Fin (n + 1) ⊕ Fin (n + 1)
def index (n t : ℕ) : Fin (n + 1) := if h : t ≤ n then ⟨t, Nat.lt_succ_of_le h⟩ else 0
def left (n t : ℕ) : Ix n := Sum.inl (index n t)
def right (n t : ℕ) : Ix n := Sum.inr (index n t)
def a (x : Ix n → α) : Word α := ⟨n + 1, x ∘ left n⟩
def b (x : Ix n → α) : Word α := ⟨n, x ∘ right n⟩
def full (x : Ix n → α) := L (a x) (b x) = n

def meanExcess (w : Weights α) (n : ℕ) :=
  (iid w (Ix n)).avg (fun x => mark (full x) *
    ((successes (a x) (b x) - L (a x) (b x) : ℕ) : ℝ)) / (iid w (Ix n)).pr full

abbrev Letters (k : ℕ) := Bool ⊕ Fin (k * (k + 2))
def heavy (k : ℕ) : Weights (Letters k) where
  q := Sum.elim (fun _ => 1 / ((k : ℝ) + 2)) (fun _ => (1 / ((k : ℝ) + 2))^2)
  pos := by intro x; cases x <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity
  norm := by
    rw [Fintype.sum_sum_type]
    simp
    field_simp
    ring

end Conditioned
end
end Myers
