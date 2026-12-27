import Ricci5.KummerB2Combination

/-! # The shifted metric, prescribed time gauge and the actual Ricci defect -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Axis
open OrthogonalSlice (lieMetric)
variable {m : ℕ} {M : MetricFamily 4 m} {V : GaugeFamily 4 m}
    {P : Param 2 → Param m} {u : Param 2} {q : X}

section
variable (M : MetricFamily 4 m) (V : GaugeFamily 4 m) (P : Param 2 → Param m) (u : Param 2)

def E (q : X) : MetricMatrix :=
  defect (axialMetric M V P (u 1)) (physicalRate M V P u q) (axialGauge V P (u 1))
    (insertSlice (u 0) q)

def product (q : X) := axialMetric M V P (u 1) (insertSlice (u 0) q)

def NN (q : X) :=
  ∑ j, against (product M V P u q) (E M V P u q) j * normal (product M V P u q) j

def NH (q : X) (j : IX) :=
  against (product M V P u q) (E M V P u q) j.succ

def HH (q : X) : Mx := fun i j => E M V P u q i.succ j.succ

def linear (q : X) : Mx :=
  fun i j => ∑ l, modes M V l (P u) q i j * heat P u l

def corrected (a : Fin 2) (q : X) : Mx :=
  fun i j => D (fun w => M (P w) q i j) a u -
    lieMetric (M (P u)) (pathLift V P u a) q i j

def velocity (q : X) (k : IX) :=
  D (fun w => pathLift V P w 0 q k) 1 u - D (fun w => pathLift V P w 1 q k) 0 u +
    verticalBracket (pathLift V P u 0) (pathLift V P u 1) q k

def materialS (q : X) : Mx := fun i j =>
  D (fun w => corrected M V P w 0 q i j) 0 u -
    lieMetric (corrected M V P u 0) (pathLift V P u 0) q i j

theorem product_eq (q) :
    product M V P u q = assemble (M (P u) q) (pathLift V P u 0 q) 1 := by
  rw [product,axialMetric,spatial_insert]
  rfl
end

theorem corrected_eq (r : FamilyRegular M V P u q) (a) :
    corrected M V P u a q = pathTensor (modes M V) P u a q := by
  ext i j
  exact modes_lift r.marked.point.phase r.marked.point.param r.marked.point.spatial a i j

theorem velocity_eq (r : FamilyRegular M V P u q) :
    velocity V P u q = mixedFirst V P u q :=
  funext (first_order (fun i => (r.phase i).of_le (by norm_num)) r.gauge r.marked.point.spatial)

theorem materialS_eq (r : FamilyRegular M V P u q) (i j) :
    materialS M V P u q i j =
      D (fun w => pathTensor (modes M V) P w 0 q i j) 0 u -
        lieMetric (pathTensor (modes M V) P u 0) (pathLift V P u 0) q i j := by
  have a : (fun w => corrected M V P w 0 q i j) =ᶠ[𝓝 u]
      fun w => pathTensor (modes M V) P w 0 q i j :=
    ((continuousAt_id.prodMk_nhds continuousAt_const).eventually r.near).mono
      fun _ h => congrFun (congrFun (corrected_eq h 0) i) j
  have b : corrected M V P u 0 =ᶠ[𝓝 q] pathTensor (modes M V) P u 0 :=
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually r.near).mono
      fun _ h => corrected_eq h 0
  rw [materialS,partial_germ_eq a,lie_germ b EventuallyEq.rfl]

end Axis
end Ricci5.Kummer.AxialGauge
