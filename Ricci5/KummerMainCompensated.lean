import Ricci5.KummerMainRawProjection
import Ricci5.KummerRecenterPhysical

/-! # The cap equation contains only higher order source terms and moment commutators -/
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

open Recenter VolumeRead EguchiHanson
open Residual
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I}
  {E : Triple} {K : Family} {N : Point → Recenter.Slice} {G : Fin 3 → Fn}

def correction (s : Setup) (l : ℝ) (E : Triple) (K : Family) (N : Point → Recenter.Slice)
    (i : Fin 3) (u : Point) :=
  (K.side u + pick (s.period l E u) (N u)) i

theorem cap_exact (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l)
    (k : Recenter.Small (s.period l E u)) :
    pick (s.period l E u) (s.baseline l E 0 u) =
      Assembly.diffusion s.slab 0 u (s.field l E) := by
  rw [← cap_projection h a b]
  exact preserved (z:=u.2) (around_regular h a b) (around_C2 h b)
    (across_d h b).differentiableAt (across_eq h _ _) k _

theorem released (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l)
    (m : K.phase u = s.period l E u) (n : Admissible (magnitude (s.period l E u)) (N u))
    (r : K.Solves ξ (N u - s.baseline l E 0 u) u)
    (w : ∀ i, G i u = s.correction l E K N i u)
    (e : s.PhaseEquation l E E 0 (s.completeForce G)) :
    K.interior ξ u = N u - s.baseline l E 0 u := by
  have d := Assembly.solve e (mem h)
  have v : (fun i => s.completeForce G i u) =
      K.side u + pick (s.period l E u) (N u) :=
    funext fun i => (s.extend_eq _ h).trans (w i)
  have q : Recenter.Small (s.period l E u) := m ▸ r.regular.small
  apply r.actual
  rw [m,pick_minus _ n (inside q.regular (baseline_testable h a b 0)),
    cap_exact h a b q,d,v,← add_sub_assoc,sub_self]

theorem stopped_drift {d : ℝ} (a : 0 ≤ d) : Drift.Speed s.slab 0 d := by
  refine ⟨a,fun _ _ => ?_,fun _ _ _ => rfl,fun _ _ => ?_,fun x _ y _ => ?_⟩
  · simp
  · simpa using! a
  · simp only [Pi.zero_apply,sub_self,abs_zero]
    exact mul_nonneg a (close_dist x y).nn

end Setup

end Ricci5.Kummer.Main
