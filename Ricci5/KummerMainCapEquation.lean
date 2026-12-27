import Ricci5.KummerMainPeriodCurves
import Ricci5.KummerMainHybrid
import Ricci5.KummerALEMultiplier

/-! # Exact physical moments of the residual on the whole time slab -/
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

open EguchiHanson
variable {E : Triple} {B : Fn} {R : Point → Space4 → Mat4}

def projectedForce (s : Setup) (l : ℝ) (E : Triple) (B : Fn)
    (R : Point → Space4 → Mat4) (i : Fin 3) (u : Point) : ℝ :=
  ALE.project (s.period l E u) (s.baseline l E B u - R u) i

theorem physical_regular (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) :
    ALE.regular (s.period l E u) := around_regular h a b u.2

theorem baseline_testable (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l) (B : Fn) :
    ALE.Testable (s.actual l E u) (s.baseline l E B u) :=
  ALE.core_integrable (z:=u.2) (around_regular h a b) (around_C2 h b)
    (across_d h b).differentiableAt (across_eq h _ _) (B u)

theorem force_eq (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l)
    (k : ALE.Testable (s.actual l E u) (R u)) :
    (fun i => s.projectedForce l E B R i u) =
      Assembly.diffusion s.slab B u (s.field l E) - ALE.project (s.period l E u) (R u) := by
  rw [←cap_projection h a b,←ALE.Testable.project_sub (v:=s.period l E u)
    (baseline_testable h a b B) k]
  rfl

theorem projected_zero (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l)
    (k : ALE.Testable (s.actual l E u) (R u))
    (e : s.PhaseEquation l E E B (s.completeForce (s.projectedForce l E B R))) :
    ALE.project (s.period l E u) (R u) = 0 := by
  have z := Assembly.solve e (mem h)
  have p := force_eq (B:=B) h a b k
  have t : (fun j => s.completeForce (s.projectedForce l E B R) j u) =
      fun j => s.projectedForce l E B R j u := funext fun _ => s.extend_eq _ h
  rw [t] at z
  rw [←z] at p
  exact sub_eq_self.mp p.symm

theorem multiplier_zero (h : u ∈ s.domain) (a : 0 < l) (b : E ∈ s.ball l)
    {Λ : Period} (m : R u = ALE.inject (s.period l E u) Λ)
    (e : s.PhaseEquation l E E B (s.completeForce (s.projectedForce l E B R))) :
    Λ = 0 ∧ R u = 0 := by
  have g := physical_regular h a b
  have k : ALE.Testable (s.actual l E u) (R u) := by
    rw [m]; exact ALE.inject_integrable g Λ
  have y := projected_zero h a b k e
  rw [m,ALE.project_inject g] at y
  exact ⟨y,by rw [m,y,ALE.inject_zero]⟩

end Setup

end Ricci5.Kummer.Main
