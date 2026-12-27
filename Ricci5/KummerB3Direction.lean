import Ricci5.KummerB3Straight

/-! # Reading a bounded measurable direction in a compact set of frames -/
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

structure Direction (A : X → Mat) : Prop where
  symmetric : ∀ x, (A x)ᵀ = A x
  measurable : @Measurable X Mat _ (borel Mat) A
  bounded : ∃ C, ∀ x, ‖A x‖ ≤ C

theorem Direction.realize {A : X → Mat} (d : Direction A) (μ : Measure X) :
    ∃ r : MetricPath (model μ), r.g = (fun s x => 1 + s • A x) ∧ r.U 0 = A ∧
      (∀ᶠ s in 𝓝 0, ∀ x, (r.g s x).PosDef) := by
  let _ := borel Mat
  let _ : BorelSpace Mat := ⟨rfl⟩
  obtain ⟨C,k⟩ := d.bounded
  let K := Metric.closedBall (0:Mat) C ∩ {M | Mᵀ = M}
  have comp : IsCompact K := (isCompact_closedBall (0:Mat) C).inter_right
    (isClosed_eq (continuous_id (X:=Mat)).matrix_transpose continuous_id)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp comp
  have a (x) : A x ∈ K :=
    ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using k x,d.symmetric x⟩
  let key : X → K := fun x => ⟨A x,a x⟩
  have t : @Measurable X K _ (borel K) key := by
    rw [← BorelSpace.measurable_eq (α:=K)]
    exact d.measurable.subtype_mk
  let p := straight (fun y : K => y.val) continuous_subtype_val (fun y => y.property.2)
  exact ⟨p.path μ key t,rfl,rfl,(p.field key t).positive⟩

end TwoForms
end Ricci5.Kummer.Projection.Tensor

