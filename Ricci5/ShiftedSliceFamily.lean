import Ricci5.ShiftedSliceSmooth
import Ricci5.ShiftedSliceTransfer

/-! The chart metric G=dz²+γ(dx+β dz,dx+β dz), and its time gauge.
The lapse, shift and regularity now follow from their definitions. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

variable {m : ℕ} {M : MetricFamily d m} {V : GaugeFamily d m}
  {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}

def familyBlock (M : MetricFamily d m) (V : GaugeFamily d m)
    (P : CoordinateSpace 2 → CoordinateSpace m)
    (w : CoordinateSpace 2 × CoordinateSpace d) :=
  assemble (M (P w.1) w.2) (pathLift V P w.1 0 w.2) 1

def axialMetric (M : MetricFamily d m) (V : GaugeFamily d m)
    (P : CoordinateSpace 2 → CoordinateSpace m)
    (t : ℝ) (x : CoordinateSpace (d+1)) := familyBlock M V P (spatialState t x)

def familyGauge (V : GaugeFamily d m) (P : CoordinateSpace 2 → CoordinateSpace m)
    (w : CoordinateSpace 2 × CoordinateSpace d) : CoordinateSpace (d+1) :=
  Fin.cons 0 (pathLift V P w.1 1 w.2)

def axialGauge (V : GaugeFamily d m) (P : CoordinateSpace 2 → CoordinateSpace m)
    (t : ℝ) (x : CoordinateSpace (d+1)) := familyGauge V P (spatialState t x)

theorem FamilyRegular.block (h : FamilyRegular M V P u q) (i j : Fin (d+1)) :
    ContDiffAt ℝ 2
      (fun w : CoordinateSpace 2 × CoordinateSpace d => familyBlock M V P w i j) (u,q) := by
  apply assemble_smooth (A:=fun w : CoordinateSpace 2 × CoordinateSpace d => M (P w.1) w.2)
    (b:=fun w => pathLift V P w.1 0 w.2)
  · exact fun i j => (h.metric i j).comp (f:=relativePoint P) (u,q) h.chart
  · exact h.lift 0

theorem FamilyRegular.block_near (h : FamilyRegular M V P u q) :
    ∀ᶠ w in 𝓝 (u,q), (familyBlock M V P w).PosDef ∧ lapse (familyBlock M V P w)=1 := by
  filter_upwards [h.chart.continuousAt.eventually h.positive] with w hw
  exact ⟨assemble_pos hw one_pos,assemble_depth hw one_pos⟩

theorem FamilyRegular.ambient (h : FamilyRegular M V P u q) :
    RegularAt (axialMetric M V P (u 1)) (insertSlice (u 0) q) ∧
    ∀ᶠ x in 𝓝 (insertSlice (u 0) q), depth (axialMetric M V P (u 1)) x=1 := by
  have a := (spatial_smooth (d:=d) (u 1)).contDiffAt (x:=insertSlice (u 0) q)
  have near := h.block_near
  rw [← spatial_insert u q] at near
  have e := a.continuousAt.eventually near
  refine ⟨⟨e.mono fun _ f => f.1,?_⟩,e.mono fun _ f => f.2⟩
  intro i j
  have r := h.block i j
  rw [← spatial_insert u q] at r
  exact r.comp (f:=spatialState (u 1)) _ a

theorem FamilyRegular.time_depth (h : FamilyRegular M V P u q) :
    ∀ᶠ t in 𝓝 (u 1), depth (axialMetric M V P t) (insertSlice (u 0) q)=1 := by
  have b := h.block_near
  rw [← spatial_insert u q] at b
  exact ((time_smooth (insertSlice (u 0) q)).continuous.continuousAt.eventually b).mono
    fun _ f => f.2

def physicalRate (M : MetricFamily d m) (V : GaugeFamily d m)
    (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) (q : CoordinateSpace d) : CoordinateMatrix (d+1) :=
  fun i j => deriv (fun t => axialMetric M V P t (insertSlice (u 0) q) i j) (u 1)

theorem FamilyRegular.rate (h : FamilyRegular M V P u q) (s : Set ℝ) (i j : Fin (d+1)) :
    HasDerivWithinAt (fun t => axialMetric M V P t (insertSlice (u 0) q) i j)
      (physicalRate M V P u q i j) s (u 1) := by
  have b := h.block i j
  rw [← spatial_insert u q] at b
  have c := b.comp (f:=fun t => spatialState t (insertSlice (u 0) q)) (u 1)
    (time_smooth (insertSlice (u 0) q)).contDiffAt
  exact (c.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt

theorem FamilyRegular.chi (h : FamilyRegular M V P u q) (i : Fin (d+1)) :
    DifferentiableAt ℝ (fun y => axialGauge V P (u 1) y i) (insertSlice (u 0) q) := by
  cases i using Fin.cases with
  | zero =>
    change DifferentiableAt ℝ (fun _ => (0:ℝ)) (insertSlice (u 0) q)
    exact differentiableAt_const _
  | succ i =>
    have b := h.lift 1 i
    rw [← spatial_insert u q] at b
    exact ((b.comp (f:=spatialState (u 1)) _ (spatial_smooth _).contDiffAt).differentiableAt
      (by norm_num))

end Ricci5.LocalMetric.ShiftedSlice
