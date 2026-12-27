import Ricci5.KummerSpatialForcing
import Ricci5.KummerClassicalInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform interior third derivatives for a nonhomogeneous rough
equation. The estimate is for the classical solution, without assuming
its third differentiability. The initial jet, the derivative of the
forcing and the derivatives of the coefficient rows control the result. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice Spatial
set_option synthInstance.maxSize 8192
local instance gainJet1 : NormedAddCommGroup FullJet := inferInstance
local instance gainJet2 : NormedSpace ℝ FullJet := inferInstance
local instance gainJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance gainJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 2900000 in
theorem Estimate.spatial_gain {α ε K δ η s B J M L : ℝ} (e : Estimate α ε K δ η)
    (hs : 0 < s) (hs' : s ≤ 1) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hM : 0 ≤ M)
    (small : 256 * loss L * s ≤ η) (o : E) :
    ∃ C : ℝ, ∀ {R r : ℝ} {m : MetricField} {u : E → E},
      s < R → R ≤ 1 → OnBall u o R α B →
      (∀ x ∈ closedBall o R, RegularAt m x) →
      (∀ x ∈ closedBall o R, ∀ i k, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => m y i k) x) →
      (∀ j, DerivativeBound (roughCLM m r j) o R α M) →
      (∀ j, DerivativeBound (fun x => r * roughOne m u x j) o R α J) →
      ConnectionBounds m r (closedBall o s) s α L →
      CoefficientBounds (variation m r) o s α ε →
      ContDiffOn ℝ 3 u (ball o (s/6)) ∧
      ∀ v : E, ‖v‖ ≤ 1 → ∀ q : ℝ, q < s/6 →
        OnBall (fun x => fderiv ℝ u x v) o q α C := by
  obtain ⟨C,est⟩ := e.classical hs hs' hB (show 0 ≤ J + 2 * M * (2 * B) by positivity) small o
  refine ⟨C,?_⟩
  intro R r m u lt le h reg sm row rhs conn coeff
  obtain ⟨b,hb,br⟩ := exists_between lt
  obtain ⟨N,steps⟩ := inc_steps br
  have incR : closedBall o b ⊆ closedBall o R := closedBall_subset_closedBall br.le
  have diff (x) (hx : x ∈ ball o (s/6)) : DifferentiableAt ℝ u x :=
    (h.reg x (closedBall_subset_closedBall (by linarith : s/6 ≤ R)
      (ball_subset_closedBall hx))).differentiableAt (by norm_num)
  have bound (v : E) (hv : ‖v‖ ≤ 1) (q : ℝ) (hq : q < s/6) :
      OnBall (fun x => fderiv ℝ u x v) o q α C := by
    refine OnBall.inc_limit e.lo diff N (fun n => ?_) hq
    obtain ⟨ht,ne⟩ := steps n
    exact est hb (br.le.trans le) (h.inc_finite hv ht)
      (h.inc_value (hs.trans lt) hv ht ne)
      (fun x hx => reg x (incR hx)) (fun x hx => sm x (incR hx))
      (fun j => h.inc_forcing (hs.trans hb) le e.lo e.hi reg j (row j) (rhs j) hv ht ne)
      conn coeff
  refine ⟨gain_one (k:=2) isOpen_ball (fun x hx => (diff x hx).differentiableWithinAt) ?_,bound⟩
  intro v hv x hx
  obtain ⟨q,hq,sub⟩ := exists_between (mem_ball.mp hx)
  exact ((bound v hv q sub).reg x (mem_closedBall.mpr hq.le)).contDiffWithinAt

end Ricci5.Kummer.Schauder.SecondOrder
