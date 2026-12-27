import Ricci5.KummerFlatShape
import Ricci5.FlatCapOrbit
import Ricci5.HopfCap

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Flat signed coordinates near a half-period, with a continuous extension
around the circle. In the quarter-period cube this extension is exactly the
ordinary lift to real coordinates. -/
noncomputable section
open Set Function Metric MeasureTheory
namespace Ricci5.Kummer

def signedCoord (z : UnitAddCircle) : ℝ :=
  (dist z (-(↑((1:ℝ)/4) : UnitAddCircle)) - dist z (↑((1:ℝ)/4) : UnitAddCircle))/2

@[fun_prop] theorem continuous_signedCoord : Continuous signedCoord := by unfold signedCoord; fun_prop

theorem signedCoord_neg (z : UnitAddCircle) : signedCoord (-z) = -signedCoord z := by
  unfold signedCoord
  rw [dist_neg_neg, show dist (-z) (↑((1:ℝ)/4) : UnitAddCircle) =
    dist z (-(↑((1:ℝ)/4) : UnitAddCircle)) by simpa using dist_neg_neg z (-(↑((1:ℝ)/4) : UnitAddCircle))]
  ring

theorem signedCoord_coe {r : ℝ} (hr : |r| ≤ 1/4) : signedCoord (r : UnitAddCircle) = r := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hr
  have ne : (1:ℝ) ≠ 0 := one_ne_zero
  have hn (s : ℝ) (h : |s| ≤ 1/2) : ‖(s : UnitAddCircle)‖ = |s| :=
    (AddCircle.norm_coe_eq_abs_iff 1 ne).mpr (by simpa using h)
  unfold signedCoord
  simp only [dist_eq_norm, sub_neg_eq_add, ← AddCircle.coe_add, ← AddCircle.coe_sub]
  rw [hn _ (abs_le.mpr ⟨by linarith,by linarith⟩),hn _ (abs_le.mpr ⟨by linarith,by linarith⟩),
    abs_of_nonneg (by linarith : 0≤r+1/4),abs_of_nonpos (by linarith : r-1/4≤0)]
  ring

theorem signedCoord_lifts {z : UnitAddCircle} (hz : ‖z‖ ≤ 1/4) : (↑(signedCoord z) : UnitAddCircle) = z := by
  obtain ⟨r⟩ := z
  change ‖(r : UnitAddCircle)‖ ≤ 1/4 at hz
  have hcast : (↑(r-(round r : ℤ)) : UnitAddCircle) = (r : UnitAddCircle) := by
    rw [AddCircle.coe_sub]
    have h : (↑((round r : ℤ) : ℝ) : UnitAddCircle) = 0 := by
      simpa only [zsmul_eq_mul, mul_one] using
        (show (↑((round r) • (1:ℝ)) : UnitAddCircle) = 0 by rw [AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero])
    rw [h,sub_zero]
  rw [UnitAddCircle.norm_eq] at hz
  change (↑(signedCoord (r : UnitAddCircle)) : UnitAddCircle) = _
  rw [← hcast, signedCoord_coe hz]
  exact hcast

def latticeLift (x : Torus) : Hopf.Source := fun i => signedCoord (x i)

@[fun_prop] theorem continuous_latticeLift : Continuous latticeLift :=
  continuous_pi fun i => continuous_signedCoord.comp (continuous_apply i)

theorem lift_basisWrap {x : Hopf.Source} (h : ‖x‖ ≤ 1/4) : latticeLift (basisWrap x) = x :=
  funext fun i => signedCoord_coe ((norm_le_pi_norm x i).trans h)

theorem basisWrap_lift {x : Torus} (h : ‖x‖ ≤ 1/4) : basisWrap (latticeLift x) = x :=
  funext fun i => signedCoord_lifts ((norm_le_pi_norm x i).trans h)

def centered (x : Torus) : Hopf.Source := toBasis.symm (latticeLift x)

@[fun_prop] theorem continuous_centered : Continuous centered :=
  toBasis.symm.continuous.comp continuous_latticeLift

theorem centered_neg (x : Torus) : centered (-x) = -centered x := by
  have e : latticeLift (-x) = -latticeLift x := funext fun i => signedCoord_neg (x i)
  rw [centered,e,map_neg]
  rfl

theorem centered_small {x : Hopf.Source} (h : ‖toBasis x‖ ≤ 1/4) :
    centered (wrap x) = x := by
  rw [centered,wrap,lift_basisWrap h,ContinuousLinearEquiv.symm_apply_apply]

theorem wrap_centered_small {x : Torus} (h : ‖x‖ ≤ 1/4) : wrap (centered x) = x :=
  (wrap_onto_basis _).trans (basisWrap_lift h)

theorem wrap_origin_eq : wrap 0 = 0 := by rw [wrap,map_zero];rfl

theorem centered_origin_eq : centered 0 = 0 := by
  simpa only [wrap_origin_eq] using centered_small (x:=0) (by rw [map_zero,norm_zero];norm_num)

def cut (r : ℝ) : ℝ := min 1 (max 0 (2-16*r))
theorem cut_nonneg (r : ℝ) : 0 ≤ cut r := le_min zero_le_one (le_max_left _ _)
theorem cut_le_one (r : ℝ) : cut r ≤ 1 := min_le_left _ _
theorem cut_one {r : ℝ} (h : r≤1/16) : cut r=1 := min_eq_left ((by linarith : 1≤2-16*r).trans (le_max_right _ _))
theorem cut_zero {r : ℝ} (h : 1/8≤r) : cut r=0 := by simp [cut,max_eq_left (by linarith : 2-16*r≤0)]
@[fun_prop] theorem continuous_cut : Continuous cut := by unfold cut; fun_prop

/-- The strictly positive extension outside the core avoids dividing by an
unrelated zero of the signed coordinates far away from this particular tip. -/
def denomAt (x : Torus) : ℝ := Hopf.mass (centered x) + max 0 (‖x‖ - 1/8)
theorem denomAt_nonneg (x : Torus) : 0 ≤ denomAt x := add_nonneg (Hopf.mass_nonneg _) (le_max_left _ _)
theorem denomAt_zero_iff (x : Torus) : denomAt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have he := (add_eq_zero_iff_of_nonneg (Hopf.mass_nonneg (centered x)) (le_max_left 0 (‖x‖-1/8))).mp h
    have hn : ‖x‖ ≤ 1/8 := by linarith [le_max_right 0 (‖x‖-1/8),he.2]
    have hz := (Hopf.mass_eq_zero_iff _).mp he.1
    rw [← wrap_centered_small (x:=x) (by linarith),hz,wrap_origin_eq]
  · rintro rfl
    simp [denomAt, centered_origin_eq, Hopf.mass]

@[fun_prop] theorem continuous_denomAt : Continuous denomAt := by unfold denomAt; fun_prop
end Ricci5.Kummer
