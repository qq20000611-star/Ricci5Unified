import Ricci5.KummerParametricBall
import Ricci5.KummerRoughSystem
import Mathlib.Topology.Instances.Matrix

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth positive family of metric matrices in moving chart balls.
Compactness supplies a single inverse bound on the whole closed
cylinder. At interior points each parameter slice is a regular metric. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder
open LocalMetric (RegularAt)

structure SmoothMetricBox {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) (o : X → E) (t ρ δ : ℝ) (g : (ℝ × X) → MetricField) : Prop where
  compact : IsCompact S
  centers : Continuous o
  radius : 0 < ρ
  smooth : ∀ z ∈ chartCylinder S o t ρ δ, ∀ i j,
    ContDiffAt ℝ (⊤ : ℕ∞) (fun u : (ℝ × X) × E => g u.1 u.2 i j) z
  pos : ∀ z ∈ chartCylinder S o t ρ δ, (g z.1 z.2).PosDef

namespace SmoothMetricBox

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {S : Set X} {o : X → E} {t ρ δ : ℝ} {g : (ℝ × X) → MetricField}

theorem nonsingular (h : SmoothMetricBox S o t ρ δ g)
    (z : (ℝ × X) × E) (hz : z ∈ chartCylinder S o t ρ δ) :
    (g z.1 z.2).det ≠ 0 :=
  (h.pos z hz).det_pos.ne'

theorem regular (h : SmoothMetricBox S o t ρ δ g)
    {q : X} (hq : q ∈ S) {b : ℝ} (hb : b ∈ closedBall t ρ)
    {x : E} (hx : x ∈ ball (o q) δ) : RegularAt (g (b,q)) x := by
  constructor
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact h.pos ((b,q),y) ⟨hb,hq,ball_subset_closedBall hy⟩
  · intro i j
    have sm := h.smooth ((b,q),x) ⟨hb,hq,ball_subset_closedBall hx⟩ i j
    have ce : ContDiffAt ℝ 2 (fun y : E => ((b,q),y)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (sm.of_le (by simp : (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞))).comp x ce

theorem inverse_bound (h : SmoothMetricBox S o t ρ δ g) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ chartCylinder S o t ρ δ, ∀ i j, |(g z.1 z.2)⁻¹ i j| ≤ C := by
  let D : ((ℝ × X) × E) → I → I → ℝ := fun z i j => (g z.1 z.2)⁻¹ i j
  have cd : ContinuousOn D (chartCylinder S o t ρ δ) := by
    intro z hz
    have cg : Tendsto (fun w : (ℝ × X) × E => g w.1 w.2) (𝓝 z) (𝓝 (g z.1 z.2)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
        (h.smooth z hz i j).continuousAt
    have ci : ContinuousAt (Ring.inverse : ℝ → ℝ) (g z.1 z.2).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
      exact continuousAt_inv₀ (h.nonsingular z hz)
    have ca : ContinuousAt D z := (continuousAt_matrix_inv _ ci).tendsto.comp cg
    exact ca.continuousWithinAt
  obtain ⟨A,bound⟩ := (isCompact_chartCylinder h.compact h.centers t ρ δ).exists_bound_of_continuousOn cd
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro z hz i j
  exact (norm_le_pi_norm (D z i) j).trans ((norm_le_pi_norm (D z) i).trans
    ((bound z hz).trans (le_max_right _ _)))

end SmoothMetricBox
end Ricci5.Kummer.RealGeometry

