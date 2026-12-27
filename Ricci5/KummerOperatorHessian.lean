import Ricci5.KummerGradientAbsorption
import Ricci5.KummerRoughSystem
import Ricci5.KummerOpenJets

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Read the component estimates as operator norm bounds for the full
Fréchet derivatives, including the difference of two Hessians. -/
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
variable {O : Set E} {o p q : E} {R U B : ℝ}

theorem LocalField.smooth_two (h : LocalField O o R U (entries v)) (hp : p∈O) :
    ContDiffAt ℝ 2 v p := by
  apply contDiffAt_pi.mpr
  intro i
  exact ((h.smooth i _ hp).contDiffAt (h.domain.mem_nhds hp)).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))

theorem LocalField.first (h : LocalField O o R U (entries v)) (hp : p∈O) (i j : I) :
    df v p (Pi.single i 1) j = chartGrad (entries v) j i p :=
  (linear_partial (ContinuousLinearMap.proj j : E →L[ℝ] ℝ)
    ((h.smooth_two hp).differentiableAt (by norm_num)) i).symm

theorem LocalField.second (h : LocalField O o R U (entries v)) (hp : p∈O) (k i j : I) :
    df (df v) p (Pi.single k 1) (Pi.single i 1) j =
      D (chartGrad (entries v) j i) k p := by
  let T : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ E (Pi.single i 1 : E))
  have eq : (fun x => T (df v x)) =ᶠ[𝓝 p] chartGrad (entries v) j i :=
    by
      filter_upwards [h.domain.mem_nhds hp] with x hx
      exact h.first hx i j
  have d := ((h.smooth_two hp).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  exact (linear_partial T d k).symm.trans (partial_germ_eq eq k)

theorem op_matrix {L : E →L[ℝ] E} (hB : 0≤B) (h : ∀ i j, |L (Pi.single i 1) j| ≤ B) :
    ‖L‖ ≤ 4*B :=
  op_le L hB (fun i => (pi_norm_le_iff_of_nonneg hB).mpr (fun j => h i j))

theorem op_tensor {L : E →L[ℝ] E →L[ℝ] E} (hB : 0≤B)
    (h : ∀ k i j, |L (Pi.single k 1) (Pi.single i 1) j| ≤ B) :
    ‖L‖ ≤ 16*B :=
  (op_le L (show 0≤4*B by positivity) (fun k => op_matrix hB (h k))).trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
theorem LocalField.hessian_osc (h : LocalField O o R U (entries v)) (hp : p∈O) (hq : q∈O)
    (hB : 0≤B) (z : ∀ j i k, |D (chartGrad (entries v) j i) k p -
      D (chartGrad (entries v) j i) k q| ≤ B*‖p-q‖^α) :
    dist (df (df v) p) (df (df v) q) ≤ (16*B)*dist p q^α := by
  erw [dist_eq_norm (df (df v) p) (df (df v) q),dist_eq_norm p q]
  rw [mul_assoc]
  apply op_tensor (by positivity)
  intro k i j
  simpa only [ContinuousLinearMap.sub_apply,Pi.sub_apply,h.second hp,h.second hq] using! z j i k

end SecondOrder
end Ricci5.Kummer.Schauder
