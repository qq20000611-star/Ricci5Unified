import Ricci5.KummerShelterPhysical
import Ricci5.KummerMarkScale

/-! # Two-parameter scaling of the moving marking and its derivative -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

open Twisted
open Ribbon (flow pad push)

open Collar
variable {a : ℝ}

omit [FlatShape] in
theorem normalizedForward (h : Band v) (m : 0 < a) (k : 0 < r) (q : C2) :
    turn (a^2 • v,r • q) = r • forward (r^2/a) (v,q) := by
  have e := div_pos (sq_pos_of_pos k) m
  simp only [turn,forward,wind,ite_eq_left e,relation h m k,go_scale _ k]

omit [FlatShape] in
theorem normalizedBack (h : Band v) (m : 0 < a) (k : 0 < r) (q : C2) :
    back (guide (a^2 • v)) (r • q) = r • inverse (r^2/a) (v,q) := by
  have e := div_pos (sq_pos_of_pos k) m
  simp only [inverse,unwind,ite_eq_left e,relation h m k,back_scale _ k]

theorem normalizedD (h : Band v) (m : 0 < a) (k : 0 < r) (q : C2) (w : Spin) (y : C2) :
    fderiv ℝ turn (a^2 • v,r • q) (a^2 • w,r • y) =
      r • fderiv ℝ (forward (r^2/a)) (v,q) (w,y) := by
  have l := line ((turn_smooth (h.rescale (sq_pos_of_pos m)) (r • q)).differentiableAt
    (by simp)) (a^2 • w,r • y)
  have t := (line ((regular_at h (r^2/a) q).2.differentiableAt (by simp)) (w,y)).const_smul r
  refine l.unique (t.congr_of_eventuallyEq ?_)
  filter_upwards [(ray_tendsto v w).eventually h.nearby] with z g
  change turn (ray (a^2 • v) (a^2 • w) z,ray (r • q) (r • y) z) = _
  rw [scaled_ray,scaled_ray,normalizedForward g m k]
  rfl

end Ricci5.Shelter
