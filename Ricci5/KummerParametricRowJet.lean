import Ricci5.KummerRoughSchauder
import Mathlib.Analysis.Calculus.MeanValue

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The spatial three-jet of a row yields the full two-derivative
Hölder estimate on a ball of diameter at most one. Subtracting jets
before estimating retains the small parameter in the third derivative. -/
noncomputable section
open Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder
local notation "df" => fderiv ℝ

set_option synthInstance.maxSize 4096
local instance row2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance row2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance row3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance row3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

def spatialRowJet (v : E → E) (x : E) :=
  (v x, df v x, df (df v) x, df (df (df v)) x)

private theorem row_hessian_sub {u v : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    df (df (u-v)) x = df (df u) x - df (df v) x := by
  have he : df (u-v) =ᶠ[𝓝 x] df u - df v := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with z a b
    exact fderiv_sub (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))
  exact he.fderiv_eq.trans (fderiv_sub
    ((hu.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
    ((hv.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)))

theorem spatialRowJet_sub {u v : E → E} {x : E}
    (hu : ContDiffAt ℝ 3 u x) (hv : ContDiffAt ℝ 3 v x) :
    spatialRowJet (u-v) x = spatialRowJet u x - spatialRowJet v x := by
  have he : df (df (u-v)) =ᶠ[𝓝 x] df (df u) - df (df v) := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with z a b
    exact row_hessian_sub (a.of_le (by norm_num)) (b.of_le (by norm_num))
  have d {w : E → E} (hw : ContDiffAt ℝ 3 w x) : DifferentiableAt ℝ (df (df w)) x :=
    ((hw.fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1)
      (by norm_num)).differentiableAt (by norm_num)
  have third : df (df (df (u-v))) x = df (df (df u)) x - df (df (df v)) x := he.fderiv_eq.trans (fderiv_sub (d hu) (d hv))
  rw [spatialRowJet,third,row_hessian_sub (hu.of_le (by norm_num)) (hv.of_le (by norm_num)),
    fderiv_sub (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))]
  rfl

theorem onBall_of_spatialRowJet {v : E → E} {o : E} {δ α C : ℝ} (le : δ ≤ 1)
    (ha : 0 < α) (hb : α < 1) (hc : 0 ≤ C)
    (sm : ∀ x ∈ closedBall o (δ/2), ContDiffAt ℝ 3 v x)
    (bound : ∀ x ∈ closedBall o (δ/2), ‖spatialRowJet v x‖ ≤ C) :
    OnBall v o (δ/2) α C := by
  simp only [spatialRowJet,Prod.norm_def,max_le_iff] at bound
  refine ⟨fun x hx => (bound x hx).1,fun x hx => (sm x hx).of_le (by norm_num),
    fun x hx => (bound x hx).2.1,fun x hx => (bound x hx).2.2.1,?_⟩
  intro x hx y hy
  have d (z : E) (hz : z ∈ closedBall o (δ/2)) : DifferentiableAt ℝ (df (df v)) z :=
    (((sm z hz).fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1)
      (by norm_num)).differentiableAt (by norm_num)
  have h := (convex_closedBall o (δ/2)).norm_image_sub_le_of_norm_fderiv_le d
    (fun z hz => (bound z hz).2.2.2) hy hx
  have small : dist x y ≤ 1 := by
    linarith [mem_closedBall.mp hx,mem_closedBall.mp hy,dist_triangle_right x y o]
  rw [dist_eq_norm]
  rw [← dist_eq_norm x y] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (by simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg small ha.le hb.le) hc)

end Ricci5.Kummer.RealGeometry
