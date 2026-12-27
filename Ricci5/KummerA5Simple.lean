import Ricci5.KummerA5ViewRates

/-! # A quantitative real simple-root lemma independent of the sign of the slope -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def segment (x d : ℝ) := Icc (x-d) (x+d)

variable {f g : ℝ → ℝ} {x y u v d A m ε : ℝ}

theorem in_segment : y ∈ segment x d ↔ |y-x| ≤ d := by
  rw [segment,mem_Icc,abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem self_segment (x : ℝ) (d : 0 ≤ m) : x ∈ segment x m := in_segment.mpr (by simpa)

theorem affine_error (a : ∀ z, HasDerivAt f (g z) z)
    (h : ∀ z ∈ uIcc u v, |g z - A| ≤ ε) :
    |f v - f u - A*(v-u)| ≤ ε*|v-u| := by
  have k := AxisHeat.real_segment (f:=fun z => f z-A*z) (g:=fun z => g z-A)
    (u:=u) (v:=v) (fun z => (a z).sub (by
      simpa only [mul_one] using! (hasDerivAt_id' z).const_mul A)) h
  rwa [show f v - f u - A*(v-u) = (f v-A*v)-(f u-A*u) by ring]

structure RootWindow (f : ℝ → ℝ) (x d m : ℝ) : Prop where
  root : ∃ z ∈ segment x d, f z = 0
  slope : ∀ u ∈ segment x d, ∀ v ∈ segment x d, m*|v-u| ≤ |f v-f u|

theorem RootWindow.unique (a : RootWindow f x d m) (l : 0 < m) (i : u ∈ segment x d)
    (j : v ∈ segment x d) (w : f u = 0) (k : f v = 0) : u = v := by
  have e := a.slope u i v j
  rw [w,k,sub_zero,abs_zero] at e
  by_contra h
  exact (mul_pos l (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h)))).not_ge e

theorem stable_root (b : 0 < d) (n : 0 < m) (l : 3*m ≤ |A|)
    (a : ∀ z, HasDerivAt f (g z) z) (h : ∀ z ∈ segment x d, |g z - A| ≤ m)
    (v : |f x| < m*d) : RootWindow f x d m := by
  have e (s : ℝ) (i : s ∈ segment x d) (t : ℝ) (j : t ∈ segment x d) :
      |f t-f s-A*(t-s)| ≤ m*|t-s| :=
    affine_error a (fun _ w => h _ (uIcc_subset_Icc i j w))
  have z := self_segment x b.le
  have j : x-d ≤ x+d := by linarith
  have r := e x z _ (right_mem_Icc.mpr j)
  have w := e x z _ (left_mem_Icc.mpr j)
  rw [add_sub_cancel_left,abs_of_pos b,abs_le] at r
  rw [show x-d-x = -d by ring,abs_neg,abs_of_pos b,abs_le] at w
  have t := abs_lt.mp v
  have c : ContinuousOn f (segment x d) := fun y _ => (a y).continuousAt.continuousWithinAt
  constructor
  · rcases le_total 0 A with u|u
    · rw [abs_of_nonneg u] at l
      exact intermediate_value_Icc j c (show (0:ℝ) ∈ Icc _ _ from
        ⟨by nlinarith [w.2,t.2],by nlinarith [r.1,t.1]⟩)
    rw [abs_of_nonpos u] at l
    exact intermediate_value_Icc' j c (show (0:ℝ) ∈ Icc _ _ from
      ⟨by nlinarith [r.2,t.2],by nlinarith [w.1,t.1]⟩)
  intro i u k p
  have s := abs_sub (f k-f i) (f k-f i-A*(k-i))
  rw [sub_sub_cancel,abs_mul] at s
  nlinarith [e _ u _ p,abs_nonneg (k-i)]

end Ricci5.Kummer.Terminal
