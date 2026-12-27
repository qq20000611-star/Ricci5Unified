import Ricci5.KummerMomentFlowUniform

/-! # Continuity of the cap integrals in the family and the varying radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.MomentFlow

open MeasureTheory Metric
open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame Transverse
open ALE (rad Spin)
open EguchiHanson.AngularForms
open Kummer.PeriodFrame (magnitude)

variable {I : Type*} {l : Filter I} {p : Ultrafilter I} {b : ℝ} {β : I → ℝ}
    {H W : I → Sections} {A B : Sections} {v : Spin} {V : I → Spin}
    {q : EulerShell} {d : Bool} {x : Space4} {X : I → Space4}

variable [FlatShape]

theorem Varies.read (k : Varies p H A) (h : Eligible A) (m : 0 < b)
    (s : Real.sqrt b ≤ 1/144) (g : Tendsto β p (𝓝 b))
    (a : ∀ᶠ i in p, Eligible (H i) ∧ 0 < β i ∧ Real.sqrt (β i) ≤ 1/144)
    (J : Kernel) :
    Tendsto (fun i => J.read (β i) (material (H i))) p (𝓝 (J.read b (material A))) := by
  rw [Metric.tendsto_nhds]
  intro ε u
  let D := ∫ q, weight q ∂VolumeRead.fixed
  have n : 0 ≤ D := integral_nonneg weight_nn
  have y : 0 < D+1 := by positivity
  let δ := ε/(D+1)
  have f : 0 < δ := div_pos u y
  have l : δ * D < ε :=
    (mul_lt_mul_of_pos_left (lt_add_one D) f).trans_eq (div_mul_cancel₀ ε y.ne')
  filter_upwards [a,k.dominated h m s g a J f] with i w v
  rw [Real.dist_eq,Kernel.read,Kernel.read,←integral_sub (w.1.int w.2.1 w.2.2 J) (h.int m s J)]
  exact (bounded_integral weight_int v).trans_lt l

omit [FlatShape] in
theorem rotate {W : I → Spin} {w : Spin} (k : Mark.Band v)
    (h : Tendsto V l (𝓝 v)) (m : Tendsto W l (𝓝 w)) :
    Tendsto (fun i => Recenter.rotate (V i) (W i)) l (𝓝 (Recenter.rotate v w)) := by
  have a := (Kummer.PeriodFrame.lift_smoothAt k.1).continuousAt.tendsto.comp h
  have r : Tendsto (fun i j => W i j / Real.pi^2) l (𝓝 (fun j => w j / Real.pi^2)) :=
    tendsto_pi_nhds.mpr fun j => (tendsto_pi_nhds.mp m j).div_const _
  exact ALE.flat.continuous.continuousAt.tendsto.comp
    ((a.mul (ALE.body.continuous.continuousAt.tendsto.comp r)).mul
      (ALE.conjugate.continuous.continuousAt.tendsto.comp a))

end Ricci5.MomentFlow
