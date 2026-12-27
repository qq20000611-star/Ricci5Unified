import Ricci5.KummerB3FrameRate

/-! # Reading the metric data in compact local frames

The disjoint union of finitely many compact subcharts is a possible K.
The selection of one chart per point need not be continuous. -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator


open FrameRate
structure MetricFrames (K X : Type*) [TopologicalSpace K]
    (b U : ℝ → X → Mat) (r : ℝ → X → ℝ) (t : ℝ) where
  key : X → K
  B : ℝ → K → Mat
  V : ℝ → K → Mat
  R : ℝ → K → ℝ
  local_eq : ∀ᶠ s in 𝓝 t, ∀ x, b s x = B s (key x) ∧
    U s x = V s (key x) ∧ r s x = R s (key x)
  inverse : Entries t B
  velocity : Entries t V
  volume : Rate t R

namespace MetricFrames
variable {K : Type*} [TopologicalSpace K] {b U : ℝ → X → Mat} {r : ℝ → X → ℝ} {t : ℝ}
  (c : MetricFrames K X b U r t)

omit [MeasurableSpace X] in
private theorem input : Entries t (fun _ (y : K × Box) => Matrix.of y.2.val) :=
  fun i j => Rate.const (show Continuous (fun y : K × Box => y.2.val i j) by
    exact (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd)))

private def select (x : X) (A : Mat) := (c.key x,unitEntries A)

def density : Multiplication (K × Box) (fun s x => change (b s x) (r s x)) t where
  key := c.select
  f s y := change (c.B s y.1) (c.R s y.1) (Matrix.of y.2.val)
  local_eq := by
    filter_upwards [c.local_eq] with s a
    intro x A
    rw [(a x).1,(a x).2.2]
    have eq (D : Mat) (z : ℝ) :
        change D z A = magnitude A • change D z (Matrix.of (unitEntries A).val) := by
      conv_lhs => rw [unit_entries A]
      simp only [change,Matrix.mul_smul,Matrix.smul_mul]
      rw [smul_comm]
    exact eq _ _
  cont := by
    have m : Entries t (fun s (y : K × Box) => c.B s y.1) :=
      fun i j => (c.inverse i j).comp continuous_fst
    exact fun i j => (m.change (c.volume.comp continuous_fst) input i j).rate

def slots : Multiplication (K × Box) (fun s x => action (U s x * b s x)) t where
  key := c.select
  f s y := action (c.V s y.1 * c.B s y.1) (Matrix.of y.2.val)
  local_eq := by
    filter_upwards [c.local_eq] with s a
    intro x A
    rw [(a x).1,(a x).2.1]
    have eq (D : Mat) :
        action D A = magnitude A • action D (Matrix.of (unitEntries A).val) := by
      conv_lhs => rw [unit_entries A]
      simp only [action,Matrix.mul_smul,Matrix.smul_mul,smul_add]
    exact eq _
  cont := by
    have m : Entries t (fun s (y : K × Box) => c.V s y.1 * c.B s y.1) :=
      fun i j => (c.velocity.mul c.inverse i j).comp continuous_fst
    exact fun i j => (m.action input i j).rate

variable [CompleteSpace H] [CompactSpace K]
include c

theorem dG (F : FormSpace μ H) {G : ℝ → End H}
    (e : ∀ᶠ s in 𝓝 t, ∀ h, F.val (G s h) =ᵐ[μ] fun x => change (b s x) (r s x) (F.val h x)) :
    DifferentiableAt ℝ G t :=
  c.density.differentiable F e

theorem dC (F : FormSpace μ H) {C : ℝ → End H}
    (e : ∀ᶠ s in 𝓝 t, F.Acts (C s) (fun x => U s x*b s x)) : DifferentiableAt ℝ C t :=
  c.slots.differentiable F e

end MetricFrames

end Ricci5.Kummer.Projection.Tensor

