import Ricci5.ShiftedSliceRealization

/-! All three defect components of the explicit metric assembled from
a family of 4-metrics. No ambient metric, shift, derivative, or
ambient curvature identity is supplied as an input. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice

theorem family_defect {m : ℕ} {M : MetricFamily 4 m} {V : GaugeFamily 4 m}
    {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2} {q : CoordinateSpace 4}
    (h : FamilyRegular M V P u q)
    (tr : TraceFreeNear M V (P u) q)
    (b : ∀ A j, bianchi (M (P u)) (modes M V A (P u)) q j=0)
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
  have H := h.marked
  have t := H.trace_zero tr
  have v := H.div_zero h.spatial_modes tr b
  have f := fun i j => (H.ricci i j).trans (rf i j)
  have c : ∀ᶠ y in 𝓝 (insertSlice (u 0) q), axialGauge V P (u 1) y 0=0 :=
    Eventually.of_forall fun _ => rfl
  have g : OrthogonalSlice.tangential (axialGauge V P (u 1)) (u 0) =ᶠ[𝓝 q]
      pathLift V P u 1 := Filter.EventuallyEq.of_eq (in_fibre V P u)
  exact marked_defect (s:=Set.univ) (Set.mem_univ _) (uniqueDiffWithinAt_univ)
    H h.ambient.2 (h.time_depth.filter_mono nhdsWithin_le_nhds)
    (h.rate Set.univ) c h.chi t v f (fun A => (h.phase A).of_le (by norm_num)) h.gauge g
    (Eventually.of_forall (in_axis V P u q)) h.param_modes h.spatial_modes

end Ricci5.LocalMetric.ShiftedSlice
