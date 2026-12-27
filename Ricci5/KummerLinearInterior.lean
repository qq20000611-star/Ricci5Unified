import Ricci5.KummerRoughSchauder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Transport of the interior bounds from a fixed normalized linear
frame at a point to the original coordinates. The two linear maps
act on the domain and the components separately. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
local notation "df" => fderiv ℝ
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def transfer (L : V →L[ℝ] V) (T : E →L[ℝ] E) : (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] V) :=
  ((ContinuousLinearMap.compL ℝ E E V).flip T).comp ((ContinuousLinearMap.compL ℝ E V V) L)

theorem transport_derivative (L : V →L[ℝ] V) (T : E →L[ℝ] E) {w : E → V} {p : E}
    (h : DifferentiableAt ℝ w (T p)) :
    df (fun x => L (w (T x))) p = transfer L T (df w (T p)) := by
  have a := (L.hasFDerivAt.comp p (h.hasFDerivAt.comp p T.hasFDerivAt)).fderiv
  exact a

theorem transport_second (L : V →L[ℝ] V) (T : E →L[ℝ] E) {w : E → V} {p : E}
    (h : ContDiffAt ℝ 2 w (T p)) :
    df (df (fun x => L (w (T x)))) p = transfer (transfer L T) T (df (df w) (T p)) := by
  have a : df (fun x => L (w (T x))) =ᶠ[𝓝 p] (fun x => transfer L T (df w (T x))) := by
    filter_upwards [T.continuous.continuousAt.eventually (h.eventually (by decide))] with y hy
    exact transport_derivative L T (hy.differentiableAt (by norm_num))
  rw [a.fderiv_eq]
  exact transport_derivative (transfer L T) T
    ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))

theorem map_dist (L : V →L[ℝ] V) (x y : V) :
    dist (L x) (L y) ≤ ‖L‖*dist x y := by
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact L.le_opNorm _

variable {o : E} {v : E → E} {R C α : ℝ}

theorem OnBall.transport (L T : E →L[ℝ] E) (h : OnBall v (T o) R α C)
    (ha : 0≤α) {s : ℝ} (sub : ∀ x∈closedBall o s, T x∈closedBall (T o) R) :
    OnBall (fun x => L (v (T x))) o s α
      (max (max (‖L‖*C) (‖transfer L T‖*C))
        (max (‖transfer (transfer L T) T‖*C) (‖transfer (transfer L T) T‖*C*‖T‖^α))) := by
  let P := transfer L T
  let Q := transfer P T
  have reg x hx := h.reg _ (sub x hx)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    exact ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (h.value _ (sub x hx)) (norm_nonneg _))).trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro x hx
    exact L.contDiff.contDiffAt.comp x ((reg x hx).comp x T.contDiff.contDiffAt)
  · intro x hx
    rw [transport_derivative _ _ ((reg x hx).differentiableAt (by norm_num))]
    exact ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (h.grad _ (sub x hx)) (norm_nonneg _))).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro x hx
    rw [transport_second _ _ (reg x hx)]
    exact ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (h.second _ (sub x hx)) (norm_nonneg _))).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro x hx y hy
    rw [transport_second _ _ (reg x hx),transport_second _ _ (reg y hy)]
    have hc := (norm_nonneg _).trans (h.value _ (sub x hx))
    have H := (h.osc _ (sub x hx) _ (sub y hy)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (map_dist T x y) ha) hc)
    rw [Real.mul_rpow (norm_nonneg _) dist_nonneg] at H
    refine ((map_dist Q _ _).trans (mul_le_mul_of_nonneg_left H (norm_nonneg _))).trans ?_
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg dist_nonneg _)

end SecondOrder
end Ricci5.Kummer.Schauder
