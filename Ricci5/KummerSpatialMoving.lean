import Ricci5.KummerSpatialCoframe

/-! # The covariant derivative of moving frame vectors in Euler coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix EguchiHanson EguchiHanson.AngularForms
open EguchiHanson.AngularForms.FrameJet (co conn direction_diff invert frame_skew)
variable {a : ℝ} {x y z : Space4} {H : Space4 → Form Space4} {i j k l : Fin 4}

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem cancel (i : Fin 4) (v : Space4) :
    fderiv ℝ (θ a) x v (basis a i x) + θ a x (fderiv ℝ (basis a i) x v) = 0 := by
  let q := ray x v
  have u : HasDerivAt (fun t => θ a (q t) (basis a i (q t)))
      (fderiv ℝ (θ a) x v (basis a i x) + θ a x (fderiv ℝ (basis a i) x v)) 0 := by
    simpa only [q,ray_zero] using! (line (θ_diff ha hx) v).clm_apply
      (line (direction_diff ha hx i) v)
  have e : (fun _ => unit i) =ᶠ[𝓝 (0:ℝ)] (fun t => θ a (q t) (basis a i (q t))) :=
    ((ray_tendsto x v).eventually ((isOpen_chart a).eventually_mem hx)).mono
      fun _ l => (θ_basis ha l i).symm
  exact (u.congr_of_eventuallyEq e).unique (hasDerivAt_const _ _)

theorem connection (i j : Fin 4) :
    fderiv ℝ (basis a j) x (basis a i x) + C a x (basis a i x) (basis a j x) =
      ∑ k, frameConnection a (x 0) i k j • basis a k x := by
  apply θ_injective ha hx
  rw [map_add,transport_frame ha hx,←add_assoc,add_comm _ (fderiv ℝ (θ a) _ _ _),
    cancel ha hx,zero_add,θ_basis ha hx]
  simp only [map_sum,map_smul,θ_basis ha hx]
  rw [←expand (multiply (frameConnection a (x 0) i) (unit j))]
  simp only [multiply_unit]

end Ricci5.Spatial
