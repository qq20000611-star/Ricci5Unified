import Ricci5.KummerCompactSpatialGain
import Ricci5.KummerSpatialConnection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The local gain on a smooth metric box is homogeneous in the
size of the solution and its forcing. All constants are independent
of the selected parameter and the centre. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer
open Schauder Schauder.SecondOrder Spatial
open LocalMetric (RegularAt)
open LocalMetric.ShiftedSlice (roughOne)

theorem Spatial.DerivativeBound.rescale {f : E → ℝ} {o : E} {R α B a : ℝ}
    (ha : 0 < a) (h : DerivativeBound f o R α (B*a)) :
    DerivativeBound (a⁻¹ • f) o R α B := by
  have hb := nonneg_of_mul_nonneg_left h.nonneg ha
  refine ⟨hb,fun x hx => (h.diff x hx).const_smul _,?_,?_⟩
  · intro x hx
    rw [fderiv_const_smul_field,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ ha,mul_comm]
    exact h.sup _ hx
  · intro x hx y hy
    rw [fderiv_const_smul_field,Pi.smul_apply,Pi.smul_apply,←smul_sub,norm_smul,
      Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ ha,←mul_assoc,mul_comm a B]
    exact h.osc x hx y hy

namespace RealGeometry

set_option synthInstance.maxSize 8192
local instance boxGainJet1 : NormedAddCommGroup FullJet := inferInstance
local instance boxGainJet2 : NormedSpace ℝ FullJet := inferInstance
local instance boxGainJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance boxGainJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 2900000 in
theorem SmoothMetricBox.spatial_gain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {o : X → E} {t ρ δ α : ℝ} {g : (ℝ × X) → MetricField}
    (h : SmoothMetricBox S o t ρ δ g) (hd : 0 < δ) (le : δ ≤ 1/2)
    (ha : 0 < α) (hb : α < 1) (B J : ℝ) :
    ∃ s C : ℝ, 0 < s ∧ s < δ/2 ∧ 0 < C ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ,
      ∀ u : E → E, OnBall u (o q) (δ/2) α B →
      (∀ j, DerivativeBound (fun x => roughOne (g (b,q)) u x j) (o q) (δ/2) α J) →
      ContDiffOn ℝ 3 u (ball (o q) s) ∧ ∀ v : E, ‖v‖ ≤ 1 → ∀ r : ℝ, r < s →
        OnBall (fun x => fderiv ℝ u x v) (o q) r α C := by
  obtain ⟨M,_,row⟩ := h.coefficient_derivative ha hb le
  obtain ⟨K,ck,pos,mat⟩ := h.compact_matrices
  obtain ⟨L,conn⟩ := h.connection_bounds hd le ha hb
  obtain ⟨s,C,hs,lt,hc,est⟩ := compact_spatial_gain (h.compact.image h.centers) ck pos
    (half_pos hd) (by linarith) ha hb B J M L
  refine ⟨s,C,hs,lt,hc,?_⟩
  intro q hq b hit u bound rhs
  have sub := closedBall_subset_closedBall (x:=o q) (half_le_self hd.le)
  refine est (o q) (mem_image_of_mem o hq) (g (b,q)) u (fun x hx => mat q hq b hit x (sub hx))
    bound (fun x hx => h.regular hq hit (closedBall_subset_ball (half_lt_self hd) hx)) ?_
    (fun j => (row q hq b hit j).transfer (half_le_self hd.le) le_rfl
      (fun _ _ => Filter.EventuallyEq.rfl)) rhs
    ((conn q hq b hit).restrict sub (half_pos hd).le (half_le_self hd.le) ha.le)
  intro x hx i k
  have ce : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E => ((b,q),y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  exact (h.smooth ((b,q),x) ⟨hit,hq,sub hx⟩ i k).comp x ce

end RealGeometry
end Ricci5.Kummer
