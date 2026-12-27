import Ricci5.KummerClosedDirection

/-! The axial error formula from closed fixed-volume directions,
the one-form equation and fibre Ricci flatness. -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal Bundle
namespace Ricci5.CompactFibre
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [I.Boundaryless] [T2Space X] [CompactSpace X] [SigmaCompactSpace X]

private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable {G : ℝ → SmoothRiemannianMetric I X} {t : ℝ}

open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice

variable {m : ℕ} {M : MetricFamily 4 m} {V : GaugeFamily 4 m}
  {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2} {q : CoordinateSpace 4}

theorem closed_trace_free [ConnectedSpace X]
    (h : FamilyRegular M V P u q)
    (data : ∀ᶠ w in 𝓝 (P u,q), ∀ A,
      Nonempty (ClosedDirection (I:=I) (X:=X) M V w.1 w.2 A)) :
    TraceFreeNear M V (P u) q := by
  have a := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (h.metric i j).eventually (by norm_num)
  have b := eventually_all.mpr fun A => eventually_all.mpr fun i =>
    (h.fields A i).eventually (by norm_num)
  unfold TraceFreeNear
  filter_upwards [data,eventually_eventually_nhds.mpr h.positive,a,b] with v hv pos m' f'
  intro A
  obtain ⟨d⟩ := hv A
  have c : ContDiffAt ℝ 2 (fun y => (v.1,y)) v.2 := contDiffAt_const.prodMk contDiffAt_id
  exact d.zero ⟨c.continuousAt.eventually pos,fun i j =>
    (m' i j).comp (f:=fun y => (v.1,y)) v.2 c⟩
    (fun i j => on_parameters ((m' i j).differentiableAt (by norm_num)))
    (fun i => on_fibre ((f' A i).differentiableAt (by norm_num)))

theorem closed_family_defect [ConnectedSpace X]
    (h : FamilyRegular M V P u q)
    (data : ∀ᶠ w in 𝓝 (P u,q), ∀ A,
      Nonempty (ClosedDirection (I:=I) (X:=X) M V w.1 w.2 A))
    (b : GaugeEquation M V (P u) q)
    (rf : ∀ i j, OrthogonalSlice.fibreRicci (M (P u)) q i j=0) :
    let x := insertSlice (u 0) q
    let G := axialMetric M V P (u 1)
    let E := defect G (physicalRate M V P u q) (axialGauge V P (u 1)) x
    let K := modes M V
    (∑ j, against (G x) E j * normal (G x) j) = -sizeSq G x/2 ∧
    (∀ j : Fin 4, against (G x) E j.succ =
      ∑ i, M (P u) q i j * mixedFirst V P u q i) ∧
    (∀ i j : Fin 4, E i.succ j.succ =
      (∑ A, K A (P u) q i j * heat P u A) +
        axialQuadratic V K P u q (M (P u) q)⁻¹ i j) ∧
    scalar G x= -sizeSq G x/4 := by
  exact gauged_family_defect h (closed_trace_free h data) b rf

end Ricci5.CompactFibre
