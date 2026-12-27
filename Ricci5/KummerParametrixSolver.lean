import Ricci5.KummerParametrixIteration

/-! # Bounded Euclidean parametrices and their stability on finite arrays -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

variable {I : Type*} {f g l : I → Field} {A : (I → Field) → I → Field}

variable {P₁ P₂ : I → Tower} {R : (I → Tower) → I → Field}

structure Control (T α M : ℝ) (U : I → Tower) : Prop where
  nn : 0 ≤ M
  start : ∀ i, Initial (U i)
  par : ∀ i, Par T (U i) 2 α M

def cost₂ (α : ℝ) := roughCost 1 α
def solve (f : I → Field) (i : I) := roughJet 1 (f i)

theorem Window.cost (h : Window T α δ) : 1 ≤ cost₂ α :=
  roughCost_one zero_lt_one h.frac

theorem Heat.estimate (u : Heat T V F) (k : Rough T α M F) (h : T ≤ 1^2) :
    Par T V 2 α (cost₂ α * M) := by
  have t := u.unique (Heat.rough k zero_lt_one h) (fun _ _ => rfl)
  have b := k.all_bounds zero_lt_one
  refine ⟨u.derivatives,fun w l z x => ?_,?_,?_⟩
  · rw [t w l x]
    exact b.sup w l z x
  · intro w l z x y p r e a
    rw [t w l.le p,t w l.le x]
    exact b.top w l x p e a
  intro w l z x y p r e a d
  have j : degree w ≤ 2 := by omega
  rw [t w j p,t w j x]
  exact b.time w l x p e a d

theorem Window.solutions (h : Window T α δ) (a : Source T α M f) :
    Control T α (cost₂ α * M) (solve f) := by
  have k := h.cost
  exact ⟨mul_nonneg (by linarith) a.nn,fun i => ((a.valid i).solves zero_lt_one h.close).initial,
    fun i => (a.valid i).heat zero_lt_one h.close⟩

theorem Window.difference (h : Window T α δ) (a : Source T α M f)
    (b : Source T α N g) (c : Source T α K (f-g)) :
    Control T α (cost₂ α * K) (solve f - solve g) := by
  have k (i : I) : Heat T ((solve f - solve g) i) ((f-g) i) :=
    (Heat.rough (a.valid i) zero_lt_one h.close).sub (Heat.rough (b.valid i) zero_lt_one h.close)
  exact ⟨mul_nonneg (zero_le_one.trans h.cost) c.nn,fun i => (k i).initial,
    fun i => (k i).estimate (c.valid i) h.close⟩

theorem Control.mono (h : Control T α M P₁) (l : M ≤ N) :
    Control T α N P₁ :=
  ⟨h.nn.trans l,h.start,fun i => ⟨(h.par i).jets,whole_mono (h.par i).estimates l⟩⟩

theorem Control.zero (T α : ℝ) : Control T α 0 (0 : I → Tower) := by
  refine ⟨le_refl _,fun _ _ => rfl,fun i => ⟨⟨?_,?_⟩,⟨?_,?_,?_⟩⟩⟩
  · intro w l j t ht x; exact hasDerivAt_const _ _
  · intro w l x t ht; exact hasDerivWithinAt_const _ _ _
  · intro w l z hz; simp
  · intro w l z x y p r e a; simp
  intro w l z x y p r e a d; simp

end Ricci5.Parametrix
