import Ricci5.KummerOrbitMetricCompact

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


theorem flat_frame_size : ∃ G : ℝ, 0 ≤ G ∧ ∀ (M : IndependentMarking) (w : Torus)
    (o : C2) {r : ℝ}, 0 < r → ∀ x, ‖M.scaledFrame (.window w) o r r x‖ ≤ G := by
  by_cases ne : Nonempty IndependentMarking
  case neg => exact ⟨0,le_rfl,fun M => (ne ⟨M⟩).elim⟩
  obtain ⟨N⟩ := ne
  let B : ChartTriple := fun i => N.markedTest (component i) (.window 0) 0
  refine ⟨‖B‖,norm_nonneg _,?_⟩
  intro M w o r hr x
  have e : M.scaledFrame (.window w) o r r x = B := by
    funext j
    rw [scaledFrame,liftTwo_same hr]
    exact flat_marked M N w 0 _ _ _
  rw [e]

theorem approximate_size (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    (i : ChartIndex) (o : C2) (r t : ℝ) (x : C2) {G : ℝ} (bd : ‖M.scaledFrame i o r t x‖ ≤ G) :
    ‖M.approximateTriple A i o r t x‖ ≤ 6*G := by
  have gp := (norm_nonneg _).trans bd
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 6*G)).mpr
  intro j
  let B := M.scaledFrame i o r t x
  have e : M.approximateTriple A i o r t x j = tripleMap B (A j) := by
    rw [approximateTriple,axis,←M.plane_value]
    simp only [markedPlane,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
    rfl
  have a (k : Fin 3) : ‖A j k‖ ≤ 2 := by
    have l := M.normalizer_row_sq h hn det j
    simp only [dotProduct,Fin.sum_univ_three] at l
    rw [Real.norm_eq_abs,abs_le]
    fin_cases k <;> simp <;> constructor <;> nlinarith [sq_nonneg (A j 0),sq_nonneg (A j 1),sq_nonneg (A j 2)]
  have u (k) : ‖A j k • B k‖ ≤ 2*G := by
    rw [norm_smul]
    exact mul_le_mul (a k) ((norm_le_pi_norm B k).trans bd) (norm_nonneg _) (by norm_num)
  rw [e]
  change ‖A j 0 • B 0 + A j 1 • B 1 + A j 2 • B 2‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (u 0) (u 1))) (u 2)).trans (by linarith))

theorem scale_error_le {a B : ℝ} (ha : 0 < a) (bp : 0 ≤ B) (y : Resolved) :
    B * a^(117/32:ℝ) / radiusAt a y^(5/4:ℝ) ≤ B * gain a := by
  have e : errorSize a = a^(5/4:ℝ) * gain a := by
    rw [errorSize,gain,←Real.rpow_add ha]
    norm_num
  have low : a^(5/4:ℝ) ≤ physicalWeight a y :=
    Real.rpow_le_rpow ha.le (radius_lower ha y) (by norm_num)
  change B * errorSize a / physicalWeight a y ≤ _
  rw [div_le_iff₀ (physicalWeight_pos ha y),e,mul_comm _ (gain a),←mul_assoc]
  exact mul_le_mul_of_nonneg_left low (mul_nonneg bp (Real.rpow_nonneg ha.le _))

end Ricci5.Kummer.Forms.IndependentMarking
