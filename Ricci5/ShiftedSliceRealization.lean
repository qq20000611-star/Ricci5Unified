import Ricci5.ShiftedSliceFamily
import Ricci5.ShiftedSliceModeRegularity

/-! Realize the full marked family and time gauge on the ambient
chart, including their restrictions to arbitrary fibre slices. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

variable {m : ℕ} {M : MetricFamily d m} {V : GaugeFamily d m}
  {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}

theorem FamilyRegular.markedPoint (h : FamilyRegular M V P u q) :
    MarkedPoint (axialMetric M V P) M V P u q := by
  refine ⟨h.ambient.1,?_,?_,?_,?_,?_⟩
  · rw [induced,axialMetric,spatial_insert,familyBlock,assemble_tangents]
  · rw [restrictedShift,axialMetric,spatial_insert,familyBlock,assemble_shift]
    exact h.positive.self_of_nhds
  · exact differentiableAt_pi.mpr fun A => (h.phase A).differentiableAt (by norm_num)
  · exact fun i j => on_parameters ((h.metric i j).differentiableAt (by norm_num))
  · exact fun A i => on_fibre ((h.fields A i).differentiableAt (by norm_num))

theorem FamilyRegular.marked (h : FamilyRegular M V P u q) :
    Marked (axialMetric M V P) M V P u q :=
  h.near.mono fun _ e => e.markedPoint

theorem in_fibre (V : GaugeFamily d m) (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) :
    OrthogonalSlice.tangential (axialGauge V P (u 1)) (u 0)=pathLift V P u 1 := by
  funext y k
  rw [OrthogonalSlice.tangential,axialGauge,spatial_insert]
  rfl

theorem in_axis (V : GaugeFamily d m) (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) (q : CoordinateSpace d) (z : ℝ) (k : Fin d) :
    axialGauge V P (u 1) (insertSlice z q) k.succ =
      pathLift V P (coordLine u 0 z) 1 q k := by
  have t : spatialState (u 1) (insertSlice z q)=(coordLine u 0 z,q) := by
    change (pairZT z (u 1),q) = _
    have e : pairZT z (u 1)=coordLine u 0 z := by
      have v := pair_eq (coordLine u 0 z)
      rw [coordLine_eq,coordLine_other u (show (1:Fin 2)≠0 by decide)] at v
      exact v
    rw [e]
  rw [axialGauge,t]
  rfl

theorem FamilyRegular.param_modes (h : FamilyRegular M V P u q) (A : Fin m) (i j : Fin d) :
    DifferentiableAt ℝ (fun p => modes M V A p q i j) (P u) :=
  on_parameters (modes_diff h.metric h.fields A i j)

theorem FamilyRegular.spatial_modes (h : FamilyRegular M V P u q) (A : Fin m) (i j : Fin d) :
    DifferentiableAt ℝ (fun y => modes M V A (P u) y i j) q :=
  on_fibre (modes_diff h.metric h.fields A i j)

theorem FamilyRegular.gauge (h : FamilyRegular M V P u q) (A : Fin m) (i : Fin d) :
    DifferentiableAt ℝ (fun p => V A p q i) (P u) :=
  on_parameters ((h.fields A i).differentiableAt (by norm_num))

end Ricci5.LocalMetric.ShiftedSlice
