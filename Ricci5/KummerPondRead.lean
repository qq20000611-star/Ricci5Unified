import Ricci5.KummerConveyInverse
import Ricci5.KummerGlassRestriction

/-! # Continuous linear observations on the product of all spacetime fibers -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pond

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}

def read (c : ℝ) (q : RingAt a) (j : J) : Tensor →ₗ[ℝ] Field :=
  (LinearMap.proj j).comp (Optics.chart c q).view

theorem read_outer (q : Probe a) (c : ℝ) (j : J) (U : Tensor) (z : Y) :
    read c (.inl q) j U z = q.gain c * component U j ((Lens.zoom q.shift q.radius q.x).act z) := rfl

theorem read_core (q : Core a) (c : ℝ) (j : J) (U : Tensor) (z : Y) :
    read c (.inr q) j U z = q.gain c * Reframe.record q.mass q.b q.d U
      (atTime q.shift q.radius z) (angle q.u q.radius z) (q.p+shrink L • lateral z.2) j :=
  Rescaling.normed q c j z U

theorem read_cont (c : ℝ) (q : RingAt a) (j : J) : Continuous (read c q j) := by
  refine continuous_pi fun z => ?_
  have app (t : ℝ) (x : FiveManifold) : Continuous (fun U : Tensor => U (t,x)) :=
    continuous_apply _
  rcases q with q|q
  · simp only [read_outer]
    let y := (Lens.zoom q.shift q.radius q.x).act z
    apply Continuous.const_mul
    change Continuous (fun U : Tensor => if 0 < ρ y.2 then Outside.frame y.2 (U (y.1,project y.2)) j else 0)
    by_cases h : 0 < ρ y.2
    · simp only [ite_eq_left h]
      exact (continuous_apply j).comp
        ((Outside.frame y.2).toLinearMap.continuous_of_finiteDimensional.comp
          (app y.1 (project y.2)))
    simp only [ite_eq_right h]
    exact continuous_const
  simp only [read_core]
  apply Continuous.const_mul
  let p := CapScale.dilate q.mass (q.p+shrink L • lateral z.2)
  let u := angle q.u q.radius z
  let x := CapRead.realPoint q.b q.d p u
  let A := CapRead.site q.b q.d (arc_at u).choose
  exact (continuous_apply j).comp
    ((assign (frame q.mass)).continuous_of_finiteDimensional.comp
      ((A.pick x).toLinearMap.continuous_of_finiteDimensional.comp
        (app (atTime q.shift q.radius z) x)))

end Ricci5.Pond
