import Ricci5.KummerA1Scale

/-! # Space and past-time margins for the parabolic averaging map -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


def sample (u : Scalar) (z w : Y) : Y :=
  (z.1-(u z)^2*w.1,axisPt (sp 0 z-u z*sp 0 w))

def Margin (U V S R : ℝ) : Prop := U+12*R^2 ≤ S ∧ 3*R ≤ V

structure Sampling (D D' : Set Y) (u : Scalar) : Prop extends Scale u where
  maps : ∀ z ∈ D, ∀ w ∈ brick, sample u z w ∈ D'
  axisIn : ∀ z ∈ D, axis z ∈ D'

theorem Margin.sampling (m : Margin U V S R) (v : Scale u) (T : ℝ) :
    Sampling (cyl S T R) (cyl U T V) u := by
  have a : U ≤ S := by linarith [m.1,sq_nonneg R]
  refine ⟨v,fun z e w j => ?_,fun z e => ?_⟩
  · have h := rad_lt e
    have b := v.size z
    have d := abs_le.mp b
    have l : u z ^ 2 ≤ 4*R^2 := by nlinarith [rad_nn z]
    have r : (u z)^2*w.1 ≤ 12*R^2 := by nlinarith [mul_le_mul_of_nonneg_left j.1.2 (sq_nonneg (u z))]
    apply cyl_in
    · change U < z.1-(u z)^2*w.1 ∧ z.1-(u z)^2*w.1 < T
      have q : 0 ≤ w.1 := zero_le_one.trans j.1.1
      exact ⟨by linarith [e.1.1,m.1],by linarith [e.1.2,mul_nonneg (sq_nonneg (u z)) q]⟩
    change ‖axisPt _‖ < V
    rw [axis_norm]
    apply (abs_sub _ _).trans_lt
    rw [abs_mul]
    linarith [sp_lt e 0,m.2,mul_le_mul_of_nonneg_left (brick_space j) (abs_nonneg (u z))]
  exact smaller a (by linarith [m.2,cyl_norm e,norm_nonneg z.2]) (axis_in e)

theorem room_exists (h : U < S) (v : 0 < V) :
    ∃ R, 0 < R ∧ Margin U V S R ∧ R ≤ V ∧ R ≤ 1 := by
  let r := min (min ((S-U)/12) (V/3)) 1
  have a : r ≤ (S-U)/12 := (min_le_left _ _).trans (min_le_left _ _)
  have b : r ≤ V/3 := (min_le_left _ _).trans (min_le_right _ _)
  have c : r ≤ 1 := min_le_right _ _
  have d : 0 < r := by unfold r; have := sub_pos.mpr h; positivity
  exact ⟨r,d,⟨by nlinarith,by linarith⟩,by linarith,c⟩

theorem sample_zero (e : u z = 0) (w : Y) : sample u z w = axis z := by
  simp [sample,e,axis,sp]

theorem sample_near (z : Y) (j : w ∈ brick) : Near (axis z) (sample u z w) (2*|u z|) := by
  constructor
  · change ‖axisPt (sp 0 z - u z * sp 0 w) - axisPt (sp 0 z)‖ ≤ _
    rw [←axis_sub,axis_norm,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
    linarith [abs_nonneg (u z),mul_le_mul_of_nonneg_left (brick_space j) (abs_nonneg (u z))]
  change |z.1 - (u z)^2*w.1-z.1| ≤ _
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _),mul_pow,
    sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left (brick_time j) (sq_nonneg (u z))]

end Ricci5.Kummer.AxisChart
