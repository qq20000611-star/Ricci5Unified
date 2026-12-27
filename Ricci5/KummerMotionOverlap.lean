import Ricci5.KummerMotionTransition
import Ricci5.KummerMotionVelocity

/-! # Pulled-back metrics agree by a locally stationary coordinate change -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

variable {f : Z → ℝ} {F G : Map} {g h : Family} {z y : Z} {x : Space5} {s t : ℝ}
  {i j : Index5}

structure Overlap (P : Map) (g h : Family) (z : Z) : Prop where
  smooth : ContDiffAt ℝ ∞ P z
  stationary : StationaryAt P z
  metric : g z.1 z.2 = pull P h z.1 z.2

variable {P B : Map}

def relative (F P G : Map) := G ∘ move (P ∘ move F)

theorem relative_smooth (d : ContDiffAt ℝ ∞ F z) (p : ContDiffAt ℝ ∞ P (move F z))
    (r : ContDiffAt ℝ ∞ G (move P (move F z))) :
    ContDiffAt ℝ ∞ (relative F P G) z :=
  r.comp (f:=move (P ∘ move F)) z (move_smooth (p.comp z (move_smooth d)))

theorem Pair.recover (r : Pair B G) (z : Z) (h : Family) :
    pull G (pull B h) z.1 z.2 = h z.1 z.2 := by
  have u : B ∘ move G = Prod.snd := funext r.right
  have w : J Prod.snd z = 1 := jac_id _
  rw [←pull_comp r.inverse.contDiffAt r.direct.contDiffAt,u]
  change (J Prod.snd z)ᵀ * h z.1 z.2 * J Prod.snd z = _
  rw [w,transpose_one,one_mul,mul_one]

theorem Pair.overlap (r : Pair B G) (d : ContDiffAt ℝ ∞ F z) (a : Follows F g z)
    (b : Follows B h (move G (move P (move F z)))) (e : HeatChange P g h (move F z)) :
    Overlap (relative F P G) (pull F g) (pull B h) z := by
  have s := r.inverse.contDiffAt (x:=move P (move F z))
  refine ⟨relative_smooth d e.smooth s,r.stationary a b e,?_⟩
  rw [relative,pull_comp (e.smooth.comp z (move_smooth d)) s,pull_comp d e.smooth]
  have w : pull G (pull B h) = h := funext fun t => funext fun x => r.recover (t,x) h
  rw [w]
  have a₀ : g (move F z).1 (move F z).2 = pull P h (move F z).1 (move F z).2 :=
    e.metric.metric.self_of_nhds
  exact congrArg (fun A => (J F z)ᵀ * A * J F z) a₀

end Ricci5.Motion
