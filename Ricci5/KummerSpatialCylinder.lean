import Ricci5.KummerSpatialHolder
import Ricci5.KummerParametricBall

/-! Uniform spatial derivative bounds from a joint C² function on
moving balls. Differentiation does not move the chart centre. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Spatial

theorem cylinder_derivative_bound {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set X} {o : X → E}
    {t ρ δ α : ℝ} {F : (ℝ × X) × E → V}
    (hS : IsCompact S) (ho : Continuous o)
    (hf : ∀ z ∈ chartCylinder S o t ρ δ, ContDiffAt ℝ 2 F z)
    (ha : 0 < α) (hb : α < 1) (small : δ ≤ 1/2) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ,
      DerivativeBound (fun x => F ((b,q),x)) (o q) δ α M := by
  let L : E →L[ℝ] (ℝ × X) × E :=
    (0 : E →L[ℝ] (ℝ × X)).prod (ContinuousLinearMap.id ℝ E)
  let D := fun z => (fderiv ℝ F z).comp L
  have sm (z) (hz : z ∈ chartCylinder S o t ρ δ) : ContDiffAt ℝ 1 D z :=
    ((hf z hz).fderiv_right (m:=1) (by norm_num)).clm_comp contDiffAt_const
  obtain ⟨M,hm,val,_,osc⟩ := cylinder_bound hS ho sm
  refine ⟨M,hm,?_⟩
  intro q hq b hbt
  have deriv (x : E) (hx : x ∈ closedBall (o q) δ) :
      HasFDerivAt (fun y => F ((b,q),y)) (D ((b,q),x)) x := by
    have pair : HasFDerivAt (fun y : E => ((b,q),y)) L x :=
      (hasFDerivAt_const (𝕜:=ℝ) (b,q) x).prodMk (hasFDerivAt_id x)
    exact ((hf ((b,q),x) ⟨hbt,hq,hx⟩).differentiableAt (by norm_num)).hasFDerivAt.comp x pair
  refine ⟨hm.le,fun x hx => (deriv x hx).differentiableAt,?_,?_⟩
  · intro x hx
    rw [(deriv x hx).fderiv]
    exact val _ ⟨hbt,hq,hx⟩
  · intro x hx y hy
    rw [(deriv x hx).fderiv,(deriv y hy).fderiv]
    have size : dist x y ≤ 1 := by
      linarith [dist_triangle_right x y (o q),mem_closedBall.mp hx,mem_closedBall.mp hy]
    have pow : dist x y ≤ dist x y ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg size ha.le hb.le
    exact (osc q hq b hbt x hx y hy).trans (mul_le_mul_of_nonneg_left pow hm.le)

end Ricci5.Kummer.RealGeometry
