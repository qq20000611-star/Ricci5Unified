import Ricci5.KummerB3FramePath

/-! # Constructing a metric germ from an ordinary C² path of framed metrics -/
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


namespace TwoForms

namespace FramePath
variable {K : Type*} [TopologicalSpace K] (p : FramePath K)

open FrameRate

private theorem entries {g U : ℝ → K → Mat}
    (c : ∀ᶠ s in 𝓝 0, ∀ y, ContinuousAt (Function.uncurry g) (s,y))
    (d : ∀ᶠ s in 𝓝 0, ∀ y, ContinuousAt (Function.uncurry U) (s,y))
    (v : ∀ᶠ s in 𝓝 0, ∀ y, HasDerivAt (fun t => g t y) (U s y) s) :
    ∀ᶠ s in 𝓝 0, Entries s g := by
  filter_upwards [c,d,eventually_eventually_nhds.mpr v] with s h a k
  intro i j
  have t := (Matrix.entryLinearMap ℝ ℝ i j : Mat →ₗ[ℝ] ℝ).toContinuousLinearMap.continuous
  exact ⟨fun y => t.continuousAt.comp (h y),fun r y => U r y i j,
    k.mono fun _ m y => entry_derivative (m y) _ _,fun y => t.continuousAt.comp (a y)⟩

theorem inverse_entries : ∀ᶠ s in 𝓝 0, Entries s p.B := by
  apply entries p.cb _ p.inverse
  filter_upwards [p.cb,p.cu] with s a b
  intro y
  exact (((a y).mul (b y)).mul (a y)).neg

theorem volume_rate : ∀ᶠ s in 𝓝 0, Rate s p.R := by
  filter_upwards [p.cb,p.cu,p.cr,eventually_eventually_nhds.mpr p.volume] with s a b c e
  refine ⟨c,_,e,?_⟩
  intro y
  have l := (continuous_id (X:=Mat)).matrix_trace
  exact ((l.continuousAt.comp ((a y).mul (b y))).mul (c y)).div_const _

def field (key : X → K) (hk : @Measurable X K _ (borel K) key) : FieldPath K X where
  g s x := p.g s (key x)
  U s x := p.U s (key x)
  W x := p.W 0 (key x)
  center x := p.center (key x)
  positive := p.positive.mono fun _ h x => h (key x)
  metric := p.metric.mono fun _ h x => h (key x)
  accel x := p.accel.self_of_nhds (key x)
  frames := by
    filter_upwards [p.inverse_entries,entries p.cu p.cw p.accel,p.volume_rate] with _ a b c
    exact ⟨⟨key,p.B,p.U,p.R,.of_forall fun _ _ => ⟨rfl,rfl,rfl⟩,a,b,c⟩,hk⟩

def path [CompactSpace K] (μ : Measure X)
    (key : X → K) (hk : @Measurable X K _ (borel K) key) : MetricPath (model μ) :=
  (p.field key hk).path μ

end FramePath
end TwoForms
end Ricci5.Kummer.Projection.Tensor

