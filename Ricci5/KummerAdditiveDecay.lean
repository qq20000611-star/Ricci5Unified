import Ricci5.KummerMassLinear
import Ricci5.KummerMassRemainder
import Ricci5.KummerPositiveMassJet
import Ricci5.KummerAdditiveData

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The common normalization of all sixteen areas and its reciprocal
have derivatives of size O(a^4) in every positive parameter order.
Rationalization exposes a single, parameter-independent linear
functional whose norm is the relative volume loss. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration

theorem mass_remainder_eq (P : BackgroundScale) {c : ℝ} (hc : 0 < c)
    {u : Tip → ℝ} (h : c⁻¹ • u ∈ closedBall (0:Tip → ℝ) (Real.pi/8)) :
    massFactor ((c,massWeights P),u) = c + massLinear P (massRemainder ((c,massWeights P),u)) ∧
    (massFactor ((c,massWeights P),u))⁻¹ =
      c⁻¹ + massLinear P (invMassRemainder ((c,massWeights P),u)) := by
  let x : MassData := ((c,massWeights P),u)
  have rad : 0 < massRad (massWeights P) (massInput x) := massRad_pos (massWeights_mem P) h
  have pos : 0 < massRoot x := Real.sqrt_pos.mpr rad
  have square : massRoot x ^ 2 = massRad (massWeights P) (massInput x) := Real.sq_sqrt rad.le
  have first : massFactor x = c + massLinear P (massRemainder x) := by
    let v := fun t => (1 + massInput x t / Real.pi)^2 - 1
    have k : massRemainder x = (c / (massRoot x + 1)) • v := by
      funext t
      change c * v t / (massRoot x+1) = _ * v t
      ring
    have sum : massLinear P v = massRoot x ^ 2 - 1 := by
      rw [massLinear_apply,square,massRad,add_sub_cancel_left]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ (v t)
    rw [k,map_smul,smul_eq_mul,sum]
    change massRoot x * c = _
    have ne : massRoot x + 1 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨first,?_⟩
  have e : invMassRemainder x = (-(c * massFactor x)⁻¹) • massRemainder x := by
    funext t
    change -massRemainder x t / (c * massFactor x) = _ * massRemainder x t
    rw [div_eq_mul_inv]
    ring
  have pos' : 0 < massFactor x := mul_pos pos hc
  change (massFactor x)⁻¹ = c⁻¹ + massLinear P (invMassRemainder x)
  rw [e,map_smul,smul_eq_mul,show massLinear P (massRemainder x) = massFactor x - c by linarith]
  field_simp
  ring

set_option maxHeartbeats 2100000 in
theorem additive_factor_decay {m : ℝ} (hm : 0 < m) :
    ∃ (r ρ : ℝ) (H : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < H n) ∧
    ∀ P : BackgroundScale, SmallScale P r → ∀ u ∈ ball (0:Tip → ℝ) ρ,
      ∀ n, 0 < n → ‖iteratedFDeriv ℝ n (additiveFactor m P) u‖ ≤ H n * P.a^4 ∧
        ‖iteratedFDeriv ℝ n (fun v => (additiveFactor m P v)⁻¹) u‖ ≤ H n * P.a^4 := by
  obtain ⟨r,c,C,hr,hc,_,get⟩ := initial_uniform_bounds hm
  obtain ⟨D,G,pos,jet⟩ := mass_remainder_bounds (C:=C) hc
  obtain ⟨K,hK,lin⟩ := massLinear_bound
  refine ⟨min r capScaleThreshold,c*(Real.pi/8),fun n => K*(D n+G n),
    lt_min hr capScaleThreshold_pos,by positivity,
    fun n => mul_pos hK (add_pos (pos n).1 (pos n).2),?_⟩
  intro P small u hu n hn
  have red {a : ℝ} (h : min r capScaleThreshold ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have bounds := get P (red (min_le_left _ _))
  let z := initialFactor m P
  obtain ⟨d,g⟩ := jet z bounds _ (massWeights_mem P) _ (ball_subset_closedBall hu)
  have e (v) (hv : v ∈ ball (0:Tip → ℝ) (c*(Real.pi/8))) :
      additiveFactor m P v = z + massLinear P (massRemainder ((z,massWeights P),v)) ∧
      (additiveFactor m P v)⁻¹ = z⁻¹ + massLinear P (invMassRemainder ((z,massWeights P),v)) := by
    have hit := areaInput_mem hm (ball_subset_closedBall
      (ball_subset_ball (mul_le_mul_of_nonneg_right bounds.1 (by positivity)) hv))
    rw [(additive_data_eq m (red (min_le_right _ _)) hit).2]
    exact mass_remainder_eq P (initialFactor_pos hm P) hit
  constructor
  · refine (positive_mass_jet (c:=z) hK.le (lin P) d ?_ n hn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (pos n).2.le) hK.le) (by positivity))
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv using (e v hv).1
  · refine (positive_mass_jet (c:=z⁻¹) hK.le (lin P) g ?_ n hn).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (pos n).1.le) hK.le) (by positivity))
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv using (e v hv).2

end Ricci5.Kummer.RealGeometry
