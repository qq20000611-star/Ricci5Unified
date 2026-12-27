import Ricci5.KummerSpatialCylinder
import Ricci5.KummerParametricMetric
import Ricci5.KummerParametricRough

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! One uniform C¹,α row estimate on the entire compact metric box. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer

theorem Spatial.DerivativeBound.transfer {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : X → V} {o : X} {R s α M N : ℝ}
    (b : Spatial.DerivativeBound f o R α M) (sub : s ≤ R) (le : M ≤ N)
    (eq : ∀ x ∈ closedBall o s, g =ᶠ[𝓝 x] f) : Spatial.DerivativeBound g o s α N := by
  have inc := closedBall_subset_closedBall (x:=o) sub
  refine ⟨b.nonneg.trans le,fun x hx =>
    (b.diff x (inc hx)).congr_of_eventuallyEq (eq x hx),?_,?_⟩
  · intro x hx
    rw [(eq x hx).fderiv_eq]
    exact (b.sup x (inc hx)).trans le
  · intro x hx y hy
    rw [(eq x hx).fderiv_eq,(eq y hy).fderiv_eq]
    exact (b.osc x (inc hx) y (inc hy)).trans
      (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg dist_nonneg _))

namespace RealGeometry
open Schauder Schauder.SecondOrder Spatial
set_option synthInstance.maxSize 8192
local instance rowJet1 : NormedAddCommGroup FullJet := inferInstance
local instance rowJet2 : NormedSpace ℝ FullJet := inferInstance
local instance rowJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance rowJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1800000 in
theorem SmoothMetricBox.coefficient_derivative {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {o : X → E} {t ρ δ α : ℝ} {g : (ℝ × X) → MetricField}
    (h : SmoothMetricBox S o t ρ δ g) (ha : 0 < α) (hb : α < 1) (small : δ ≤ 1/2) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ, ∀ j : I,
      DerivativeBound (roughCLM (g (b,q)) 1 j) (o q) δ α M := by
  choose A pos bound using fun j : I =>
    cylinder_derivative_bound (F:=fun w : (ℝ × X) × E => roughCLM (g w.1) 1 j w.2)
      h.compact h.centers
      (fun w hw => roughCLM_parametric_c2 (m:=g) (h.smooth w hw) (h.nonsingular w hw) j)
      ha hb small
  obtain ⟨M,upper⟩ := (Set.finite_range A).bddAbove
  have up (j : I) : A j ≤ M := upper (Set.mem_range_self j)
  refine ⟨M,(pos 0).trans_le (up 0),?_⟩
  intro q hq b hb' j
  exact (bound j q hq b hb').transfer le_rfl (up j) (fun _ _ => Filter.EventuallyEq.rfl)

end RealGeometry
end Ricci5.Kummer
