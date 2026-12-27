import Ricci5.MetricScaling
import Ricci5.KummerUnitScalar
import Ricci5.ShiftedSliceRealization

/-! The mixed curvature row for a general marked family. The trace gradient survives even when the Bianchi term vanishes. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
open OrthogonalSlice (fibreRicci lieMetric tangential)
set_option maxHeartbeats 2500000

variable {m : ℕ} {M : MetricFamily 4 m} {V : GaugeFamily 4 m}
    {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2} {q : CoordinateSpace 4}

theorem FamilyRegular.unit_mixed (h : FamilyRegular M V P u q) (j : Fin 4) :
    let G := axialMetric M V P (u 1)
    let T := pathTensor (modes M V) P u 0
    2*normalRow G (insertSlice (u 0) q) j.succ =
      bianchi (M (P u)) T q j - partialDeriv (fibreTrace (M (P u)) T) j q / 2 := by
  intro G T
  have H := h.marked
  have e := h.ambient.2
  have r := h.ambient.1
  have d : divS G (u 0) q j = fibreDiv (M (P u)) T q j :=
    (H.div h.spatial_modes j).trans (div_path h.spatial_modes (M (P u)) 0 j).symm
  have tr : fibreTrace (M (P u)) T =ᶠ[𝓝 q] fun x => 2 * meanK G (u 0) x := by
    filter_upwards [H.fibre,(insertSlice_smooth (u 0)).continuous.continuousAt.eventually e]
      with x hh dep
    change fibreTrace (M (P u)) (pathTensor (modes M V) P u 0) x = _
    rw [fibreTrace,← hh.strain,← hh.point.metric]
    change trace (raised G (insertSlice (u 0) x)) = _
    rw [mean_strain,show depth G (insertSlice (u 0) x) = 1 from dep,mul_one]
  rw [mixed_divergence r,e.self_of_nhds,bianchi,← d,divS_eq r e,partial_germ_eq tr,partial_scale]
  unfold G
  ring

theorem FamilyRegular.unit_scalar (h : FamilyRegular M V P u q) :
    let G := axialMetric M V P (u 1)
    let x := insertSlice (u 0) q
    scalar G x = verticalScalar (M (P u)) q -
      advance G (fun y => trace (raised G y)) x - sizeSq G x/4 - trace (raised G x)^2/4 := by
  intro G x
  have v : verticalScalar (induced G (u 0)) q = verticalScalar (M (P u)) q := by
    unfold verticalScalar
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.marked.ricci,h.marked.slice.self_of_nhds]
  rw [ShiftedSlice.unit_scalar h.ambient.1 h.ambient.2,v]

end Ricci5.LocalMetric.ShiftedSlice
