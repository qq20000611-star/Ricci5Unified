import Ricci5.KummerUpgradeDifference

/-! # Spatial derivatives commute with one another and with difference quotients -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

theorem hessian (h : ContDiffAt ℝ 2 (slice F z.1) z.2) (i j : Ix) :
    ds i (ds j F) z = fderiv ℝ (fderiv ℝ (slice F z.1)) z.2 (e i) (e j) := by
  have a := (h.fderiv_right (m:=1) le_rfl).differentiableAt one_ne_zero
  have b := (a.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) (e j) z.2)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ (slice F z.1) y (e j)) _ _ = _
  rw [b]
  simp

theorem commute (h : ContDiffAt ℝ 2 (slice F z.1) z.2) (i j : Ix) :
    ds i (ds j F) z = ds j (ds i F) z := by
  rw [hessian h,hessian h]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

theorem translate (i : Ix) (s : ℝ) : ContDiff ℝ ∞ (fun y : E => y+s • e i) := by fun_prop

theorem ds_diff (a : SpatialAt F (slide i s z)) (b : SpatialAt F z) (j : Ix) :
    ds j (diff i F s) z = diff i (ds j F) s z := by
  have d := (show DifferentiableAt ℝ (slice F z.1) (z.2+s • e i) from a).hasFDerivAt.comp z.2
    ((hasFDerivAt_id (𝕜:=ℝ) z.2).add_const (s • e i))
  have g := (d.sub (show DifferentiableAt ℝ (slice F z.1) z.2 from b).hasFDerivAt).mul_const s⁻¹
  let D := slice F z.1
  have k : slice (diff i F s) z.1 = fun y => (D (y+s • e i)-D y)*s⁻¹ := by
    funext y; exact div_eq_mul_inv _ _
  rw [ds,k]
  change fderiv ℝ (fun x => ((slice F z.1 ∘ (fun y => id y+s • e i)) - slice F z.1) x * s⁻¹) _ _ = _
  rw [g.fderiv]
  simp [diff,ds,slide,div_eq_mul_inv,mul_comm]

theorem twice_diff (a : Smooth T F (slide i s z)) (b : Smooth T F z) (k j : Ix) :
    ds k (ds j (diff i F s)) z = diff i (ds k (ds j F)) s z := by
  have d : slice (ds j (diff i F s)) z.1 =ᶠ[𝓝 z.2] slice (diff i (ds j F) s) z.1 := by
    have m : ContinuousAt (fun y : E => y+s • e i) z.2 := by fun_prop
    filter_upwards [m (a.space.eventually (by simp)),b.space.eventually (by simp)] with y g h
    have l : ContDiffAt ℝ 2 (slice F z.1) (y+s • e i) := g
    exact ds_diff (z:=(z.1,y)) (l.differentiableAt (by simp)) (h.differentiableAt (by simp)) j
  exact (dx_congr d k).trans (ds_diff (i:=i) (s:=s) (z:=z) (F:=ds j F)
    (dx_diff a.space j) (dx_diff b.space j) k)

end Ricci5.Upgrade
