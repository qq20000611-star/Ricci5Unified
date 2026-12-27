import Ricci5.KummerMainCapEquation
import Ricci5.KummerFoliationProjection

/-! # Actual local B4 reference operators supply the thermal source on the admissible phase ball -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

open Residual EguchiHanson
variable {I : Type*} [Fintype I] {E : Triple}

def b4source (s : Setup) (l : ℝ) (E : Triple) (u : Point)
    (f : Frame Space4 I) (Z : Space4 → Space4) :=
  Foliation.integrand f (s.around l E u) (s.across l E u) u.2 u.1 Z

theorem reference_eq (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l)
    (f : Frame Space4 I) (Z : Space4 → Space4) :
    EqOn (s.b4source l E u f Z) (s.baseline l E 0 u) (EguchiHanson.chart 0) :=
  fun _ m => Foliation.integrand_eq (s:=u.2) (around_regular h a b) (around_C2 h b)
    (across_d h b).differentiableAt (across_eq h _ _) f Z m

theorem phase_projection (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l)
    (f : Frame Space4 I) (Z : Space4 → Space4) :
    ALE.project (s.period l E u) (s.b4source l E u f Z) =
      Assembly.diffusion s.slab 0 u (s.field l E) :=
  (Foliation.project_congr (physical_regular h a b)
    (show EqOn _ _ ALE.box from (reference_eq h a b f Z).mono fun _ j => j.1)).trans
      (cap_projection h a b 0)

theorem b4_force (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l)
    (f : Frame Space4 I) (Z : Space4 → Space4) (R : Point → Space4 → Mat4) :
    (fun i => s.projectedForce l E 0 R i u) =
      ALE.project (s.period l E u) (s.b4source l E u f Z - R u) := by
  symm
  refine Foliation.project_congr (physical_regular h a b)
    (P₁:=s.baseline l E 0 u - R u) ?_
  intro x k
  simp only [Pi.sub_apply,reference_eq h a b f Z k.1]

end Setup

end Ricci5.Kummer.Main
