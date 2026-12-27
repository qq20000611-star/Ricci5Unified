import Ricci5.KummerLensZoom

/-! # Exact spatial derivatives in parabolic zoom coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Lens

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

theorem dilation_d (x : E) (r : ℝ) (y : E) :
    HasFDerivAt (dilation (x,r)) (r • ContinuousLinearMap.id ℝ E) y :=
  ((hasFDerivAt_id (𝕜:=ℝ) y).const_smul r).const_add x

def inspect (d t r : ℝ) (x : E) (F : Field) (y : Y) := d * F ((zoom t r x).act y)

variable {d : ℝ} {u : E} {f₀ : E → ℝ}

theorem dx_zoom (h : DifferentiableAt ℝ f₀ (dilation (x,r) u)) (d : ℝ) (i : Ix) :
    dx i (fun y => d * f₀ (dilation (x,r) y)) u =
      d*r * dx i f₀ (dilation (x,r) u) := by
  have q := (h.hasFDerivAt.comp u (dilation_d x r u)).const_smul d
  change fderiv ℝ (d • (f₀ ∘ dilation (x,r))) u _ = _
  rw [q.fderiv]
  simp only [dx,smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,
    smul_eq_mul,mul_assoc]

theorem d2_zoom (h : ContDiffAt ℝ 2 f₀ (dilation (x,r) u)) (d : ℝ) (i j : Ix) :
    dx i (dx j (fun y => d * f₀ (dilation (x,r) y))) u =
      d*r^2 * dx i (dx j f₀) (dilation (x,r) u) := by
  have k : dx j (fun y => d * f₀ (dilation (x,r) y)) =ᶠ[𝓝 u]
      fun y => d*r * dx j f₀ (dilation (x,r) y) := by
    filter_upwards [(dilation_d x r u).continuousAt.eventually (h.eventually (by simp))] with y e
    exact dx_zoom (e.differentiableAt (by simp)) d j
  rw [dx_congr k i,dx_zoom (dx_diff h j)]
  ring

theorem ds_zoom (h : SpatialAt F ((zoom t r x).act z)) (d : ℝ) (i : Ix) :
    ds i (inspect d t r x F) z = d*r * ds i F ((zoom t r x).act z) :=
  dx_zoom (x:=x) (r:=r) (u:=z.2) (f₀:=slice F (t+r^2*z.1)) h d i

theorem ds2_zoom (h : Smooth T F ((zoom t r x).act z)) (d : ℝ) (i j : Ix) :
    ds i (ds j (inspect d t r x F)) z = d*r^2 * ds i (ds j F) ((zoom t r x).act z) :=
  d2_zoom (x:=x) (r:=r) (u:=z.2) (f₀:=slice F (t+r^2*z.1)) h.space d i j

end Ricci5.Lens
