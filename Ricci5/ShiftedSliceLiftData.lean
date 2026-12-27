import Ricci5.ShiftedSliceLine
import Ricci5.ShiftedSliceDefect
import Ricci5.ShiftedSlicePathBracket

/-! Match the actual metric shift and gauge with the lifts of the
two-parameter family. The mixed defect of the metric then contains
only first derivatives of the phase. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
variable {d m : ℕ}
variable {P : CoordinateSpace 2 → CoordinateSpace m} {u : CoordinateSpace 2}
  {q : CoordinateSpace d}

variable {F : ℝ → CoordinateSpace (d+1) → CoordinateMatrix (d+1)}
  {χ : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
  {V : GaugeFamily d m} {s : Set ℝ}

structure LiftData (F : ℝ → CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (χ : CoordinateSpace (d+1) → CoordinateSpace (d+1)) (V : GaugeFamily d m)
    (P : CoordinateSpace 2 → CoordinateSpace m) (u : CoordinateSpace 2)
    (q : CoordinateSpace d) (s : Set ℝ) : Prop where
  phase : ∀ A, ContDiffAt ℝ 2 (fun y => P y A) u
  param : ∀ A k, DifferentiableAt ℝ (fun p => V A p q k) (P u)
  spatial : ∀ A k, DifferentiableAt ℝ (fun y => V A (P u) y k) q
  beta : restrictedShift (F (u 1)) (u 0) =ᶠ[𝓝 q] pathLift V P u 0
  gauge : OrthogonalSlice.tangential χ (u 0) =ᶠ[𝓝 q] pathLift V P u 1
  temporal : ∀ᶠ r in 𝓝[s] (u 1),
    sliceShift (F r (insertSlice (u 0) q)) = pathLift V P (coordLine u 1 r) 0 q
  axial : ∀ᶠ r in 𝓝 (u 0), ∀ k : Fin d,
    χ (insertSlice r q) k.succ=pathLift V P (coordLine u 0 r) 1 q k

def betaRate (V : GaugeFamily d m) (P : CoordinateSpace 2 → CoordinateSpace m)
    (u : CoordinateSpace 2) (q : CoordinateSpace d) : CoordinateSpace d :=
  fun k => D (fun y => pathLift V P y 0 q k) 1 u

theorem bracket_congr {a b f w : CoordinateSpace d → CoordinateSpace d}
    (v : a =ᶠ[𝓝 q] f) (r : b =ᶠ[𝓝 q] w) (k : Fin d) :
    verticalBracket a b q k=verticalBracket f w q k := by
  apply Finset.sum_congr rfl
  intro i _
  have c : (fun y => a y k) =ᶠ[𝓝 q] (fun y => f y k) := v.mono fun _ e => congrFun e k
  have d : (fun y => b y k) =ᶠ[𝓝 q] (fun y => w y k) := r.mono fun _ e => congrFun e k
  rw [partial_germ_eq c,partial_germ_eq d,v.self_of_nhds,r.self_of_nhds]

theorem LiftData.shift_rate (L : LiftData F χ V P u q s) (ht : u 1∈s) (k : Fin d) :
    HasDerivWithinAt (fun t => sliceShift (F t (insertSlice (u 0) q)) k)
      (betaRate V P u q k) s (u 1) := by
  have a := line_derivative (lift_diff L.phase k (fun A => L.param A k) 0) 1
  exact a.hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    (L.temporal.mono fun _ e => congrFun e k) ht

theorem LiftData.mixed (L : LiftData F χ V P u q s)
    (c : ∀ i, DifferentiableAt ℝ (fun y => χ y i) (insertSlice (u 0) q)) (k : Fin d) :
    mixedVelocity (F (u 1)) χ (betaRate V P u q) (u 0) q k=mixedFirst V P u q k := by
  have b := compare_axial (c k.succ) (lift_diff L.phase k (fun A => L.param A k) 1)
    (L.axial.mono fun _ e => e k)
  rw [mixedVelocity,b,bracket_congr L.beta L.gauge]
  exact first_order L.phase L.param L.spatial k

end Ricci5.LocalMetric.ShiftedSlice
