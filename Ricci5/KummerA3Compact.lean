import Ricci5.KummerA3FiniteNet
import Ricci5.KummerA3Equation

/-! # Compactness of first-order feedback, without a uniform Dirichlet inverse -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Metric
variable {D : Type*} [PseudoMetricSpace D] [CompactSpace D] {α : ℝ}

/-- Samples of the values and first spatial derivatives on fixed compact
coordinate cylinders. The norm control is just a finite-strip boundedness
statement in the lower norm, with no uniformity or smallness. -/
structure FirstOrder (N : X →L[ℝ] Z) (α : ℝ) (D : Type*) [PseudoMetricSpace D] where
  sample : X → D → ℝ
  C : ℝ
  pos : 0 < C
  bounded : BoundedJets (fun u : closedBall (0:X) 1 => sample u.val) C
  control : ∀ w v e, 0 < e → (∀ x, |sample w x - sample v x| ≤ e) →
    (∀ x y, |(sample w x - sample v x) - (sample w y - sample v y)| ≤ e*dist x y^α) →
    ‖N w - N v‖ ≤ C*e

variable {N : X →L[ℝ] Z}
theorem FirstOrder.compact [CompleteSpace Z] (j : FirstOrder N α D)
    (ha : 0 < α) (hb : α < 1) : IsCompactOperator N := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall N.toLinearMap zero_lt_one).mpr
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε he
  have p := j.pos
  let e := ε/(2*j.C)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨t,ft,u⟩ := j.bounded.interpolate p ha hb ep
  refine ⟨(fun w : closedBall (0:X) 1 => N w.val) '' t,ft.image _,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨v,hv,b,d⟩ := u ⟨w,hw⟩
  apply mem_iUnion₂.mpr
  refine ⟨N v.val,⟨v,hv,rfl⟩,mem_ball.mpr ?_⟩
  change dist (N w) (N v.val) < ε
  rw [dist_eq_norm_sub]
  exact (j.control w v.val e ep b d).trans_lt (by unfold e; field_simp; linarith)
end Ricci5.Kummer.MovingCap
