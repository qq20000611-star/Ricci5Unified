import Ricci5.KummerCapLensProfile

/-! # Equality of the full metric two-jet and dual on the rescaled charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable [FlatShape] {b : Tip} {d : Bool} {p q : C2} {U W : Tensor}
  {x : E} {z : Y} {a : Arc} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

open Reading Panel AxialFamily
open Lens (zoom inspectAll)
open Outside (duration duration_pos)
open Metric
variable {L : Main.Setup} {i : Stage L} {c u v w : ℝ}

open BaseMetric (stack value_stack)
open CapScale (dilate dilate_radius)
open ALE (Spin)
variable {o : Spin} {R S : ℝ}

open Horizon (State pair)

def data (U : J → Field) (z : Y) : State := (layer U z,ProductAtlas.raise U z)

theorem data_eq (f : Collar.Fits S) (e : 0 < r) (h : Mark.Band o)
    (k : r^2 * radiusSq (p + R • lateral x) < S)
    (g : r * radiusSq (p + R • lateral x) < 64 * Mark.scale o)
    (b : Tip) (d : Bool) (s t u : ℝ) :
    data (draw r R s t p b d (Frozen.model f (r^2 • o))) (u,x) =
      pair (metric R (o,p)) x := by
  let U := draw r R s t p b d (Frozen.model f (r^2 • o))
  have a : metric R (o,p) =ᶠ[𝓝 x] fun y => live U (u,y) := by
    have a : ContinuousAt (fun y => radiusSq (p + R • lateral y)) x :=
      radiusSq_continuous.continuousAt.comp (by unfold lateral; fun_prop)
    filter_upwards [(a.const_mul (r^2)).eventually (gt_mem_nhds k),
      (a.const_mul r).eventually (gt_mem_nhds g)] with y m n
    exact (display f e h (le_of_lt m) n b d s t u).symm
  apply (Horizon.read_pair (U:=U) a _).symm
  rw [←show metric R (o,p) x = live U (u,x) from a.eq_of_nhds]
  exact definite h _ _ _

theorem scaled (f : Collar.Fits S) (e : 0 < r) (h : Mark.Band o)
    (k : r^2 * radiusSq (p + R • lateral x) < S)
    (g : r * radiusSq (p + R • lateral x) < 64 * Mark.scale ((r^2)⁻¹ • o))
    (b : Tip) (d : Bool) (s t u : ℝ) :
    data (draw r R s t p b d (Frozen.model f o)) (u,x) =
      pair (metric R ((r^2)⁻¹ • o,p)) x := by
  have a := data_eq f e (h.rescale (inv_pos.mpr (sq_pos_of_pos e))) k g b d s t u
  rw [smul_inv_smul₀ (sq_pos_of_pos e).ne'] at a
  exact a

end Ricci5.CapLens
