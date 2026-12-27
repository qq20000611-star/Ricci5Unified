import Ricci5.KummerRoughRowControl
import Ricci5.KummerOperatorHessian

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A second-order interior estimate on a fixed-radius real coordinate
box, uniform over the metric, solution, source, and original open set. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
open LocalMetric.ShiftedSlice Matrix
local notation "Γ" => christoffel
variable {m : MetricField} {v : E → E} {S : Set E} {α t L M r : ℝ}
open ChartCompactness
local notation "df" => fderiv ℝ
variable {O : Set E} {o p q : E} {R U J η ε K δ : ℝ}

structure OnBall (v : E → E) (o : E) (R α C : ℝ) : Prop where
  value : ∀ x∈closedBall o R, ‖v x‖ ≤ C
  reg : ∀ x∈closedBall o R, ContDiffAt ℝ 2 v x
  grad : ∀ x∈closedBall o R, ‖df v x‖ ≤ C
  second : ∀ x∈closedBall o R, ‖df (df v) x‖ ≤ C
  osc : ∀ x∈closedBall o R, ∀ y∈closedBall o R,
    dist (df (df v) x) (df (df v) y) ≤ C * dist x y ^ α

theorem Estimate.uniform (e : Estimate α ε K δ η)
    (hR : 0<R) (hR' : R≤1) (hu : 0≤U) (hj : 0≤J)
    (small : 256*loss L*R≤η) (o : E) :
    ∃ C : ℝ, ∀ (m : MetricField) (v : E → E) (r : ℝ) (O : Set E),
      RoughChart m v r O o R α U J L → CoefficientBounds (variation m r) o R α ε →
      OnBall v o (R/6) α C := by
  let t := R/6
  let F := 4*J+η*U
  let A := budget K δ U F
  let G := (2*U/δ+η*A)/t
  let B := (K*(2*U/δ+F+2*η*A))/t
  have he := e.eta
  have hk := e.pos
  have hd := e.step
  have ht : 0<t := by unfold t; positivity
  have hf : 0≤F := by unfold F; positivity
  have ha : 0≤A := by unfold A budget; positivity
  have hg : 0≤G := by unfold G; positivity
  have hb : 0≤B := by unfold B; positivity
  have fit : Fits o R o t := ⟨ht,by rw [dist_self]; dsimp [t]; linarith⟩
  let C := max (max U (4*G)) (max (16*(B/(2*t))) (16*(B/(2*t)^(1+α))))
  refine ⟨C,fun m v r O h coef => ?_⟩
  have rows := h.rows hR' e.lo e.hi small
  have H : InteriorBounds (chartGrad (entries v)) o R α A := e.close h.field coef hf rows
  have b (j i k : I) : ScaledBounds (D (chartGrad (entries v) j i) k) (closedBall o t)
      (2*t) α B := e.hessian h.field coef hf rows H fit j i k
  have inc : closedBall o t ⊆ closedBall o (2*t) := closedBall_subset_closedBall (by linarith)
  have sub : closedBall o t ⊆ O := (inc.trans (inside_double fit)).trans h.field.inside
  refine ⟨?_,fun x hx => h.field.smooth_two (sub hx),?_,?_,?_⟩
  · intro x hx
    apply le_trans _ (le_trans (le_max_left U (4*G)) (le_max_left _ _))
    exact (pi_norm_le_iff_of_nonneg hu).mpr (fun j => h.field.bound j x (inside_double fit (inc hx)))
  · intro x hx
    refine (op_matrix hg ?_).trans ((le_max_right _ _).trans (le_max_left _ _))
    intro i j
    rw [h.field.first (sub hx)]
    exact h.field.small_gradient e.lo e.hi fit H hd e.small e.absorb j i x (inc hx)
  · intro x hx
    refine (op_tensor (show 0 ≤ B/(2*t) by positivity) ?_).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    intro k i j
    rw [h.field.second (sub hx)]
    exact (le_div_iff₀' (by positivity)).mpr ((b j i k).1 x hx)
  · intro x hx y hy
    refine (h.field.hessian_osc (sub hx) (sub hy) (α:=α) (show 0 ≤ B/(2*t)^(1+α) by positivity)
      ?_).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg dist_nonneg _))
    intro j i k
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact (b j i k).2 x hx y hy

end SecondOrder
end Ricci5.Kummer.Schauder
