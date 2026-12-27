import Ricci5.KummerBoxSpatialGain

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact homogeneity in an arbitrary positive weight. The quotient by
the weight is taken only for the proof of the unweighted estimate. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Spatial
open LocalMetric.ShiftedSlice (roughOne)

private theorem normalized_row {g : MetricField} {u : E → E} {x : E}
    (reg : LocalMetric.RegularAt g x) (hu : ContDiffAt ℝ 2 u x) (c : ℝ) (j : I) :
    roughOne g (c • u) x j = c * roughOne g u x j := by
  have hc : ContDiffAt ℝ 2 (c • u) x := contDiffAt_const.smul hu
  have jet : fullJet (c • u) x = c • fullJet u x := by
    have h : fderiv ℝ (fderiv ℝ (c • u)) = c • fderiv ℝ (fderiv ℝ u) := by
      rw [fderiv_const_smul_field]
      exact fderiv_const_smul_field (𝕜:=ℝ) (f:=fderiv ℝ u) c
    unfold fullJet
    rw [h, fderiv_const_smul_field]
    rfl
  have e := roughCLM_apply reg hc 1 j
  rw [jet,map_smul,roughCLM_apply reg hu,one_mul,one_mul,smul_eq_mul] at e
  exact e.symm

set_option maxHeartbeats 2600000 in
theorem SmoothMetricBox.weighted_spatial_gain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {o : X → E} {t ρ δ α : ℝ} {g : (ℝ × X) → MetricField}
    (h : SmoothMetricBox S o t ρ δ g) (hd : 0 < δ) (le : δ ≤ 1/2)
    (ha : 0 < α) (hb : α < 1) (B J : ℝ) :
    ∃ s C : ℝ, 0 < s ∧ s < δ/2 ∧ 0 < C ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ,
      ∀ (a : ℝ), 0 < a → ∀ u : E → E, OnBall u (o q) (δ/2) α (B*a) →
      (∀ j, DerivativeBound (fun x => roughOne (g (b,q)) u x j) (o q) (δ/2) α (J*a)) →
      ContDiffOn ℝ 3 u (ball (o q) s) ∧ ∀ v : E, ‖v‖ ≤ 1 → ∀ r : ℝ, r < s →
        OnBall (fun x => fderiv ℝ u x v) (o q) r α (C*a) := by
  obtain ⟨s,C,hs,lt,hc,gain⟩ := h.spatial_gain hd le ha hb B J
  refine ⟨s,C,hs,lt,hc,?_⟩
  intro q hq b hit a pos u bound rhs
  have norm : OnBall (a⁻¹ • u) (o q) (δ/2) α B := by
    have e := bound.smul a⁻¹
    rw [abs_of_pos (inv_pos.mpr pos),mul_comm B a,inv_mul_cancel_left₀ pos.ne'] at e
    exact e
  have force (j : I) : DerivativeBound (fun x => roughOne (g (b,q)) (a⁻¹ • u) x j)
      (o q) (δ/2) α J := by
    apply ((rhs j).rescale pos).transfer le_rfl le_rfl
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball (half_lt_self hd) hx),
      (bound.reg x hx).eventually (by norm_num)] with z hz reg
    exact normalized_row (h.regular hq hit hz) reg a⁻¹ j
  obtain ⟨smooth,est⟩ := gain q hq b hit _ norm force
  have back : a • (a⁻¹ • u) = u := smul_inv_smul₀ pos.ne' u
  constructor
  · have hu : ContDiffOn ℝ 3 (a • (a⁻¹ • u)) (ball (o q) s) := contDiffOn_const.smul smooth
    rwa [back] at hu
  intro v hv r hr
  have val := (est v hv r hr).smul a
  rw [abs_of_pos pos,mul_comm a C] at val
  rw [← back,fderiv_const_smul_field]
  exact val

end Ricci5.Kummer.RealGeometry
