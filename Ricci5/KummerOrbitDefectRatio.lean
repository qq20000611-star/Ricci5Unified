import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitDefectProfile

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

set_option synthInstance.maxHeartbeats 500000
local instance instDefectRatioTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open Radial

theorem clipped_ratio_step {k x y a : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a)
    (h : x ≤ (1+a)*y) :
    min k x - min k y ≤ k*a := by
  rcases le_total k y with l|l
  · rw [min_eq_left l]
    exact (sub_nonpos.mpr (min_le_left _ _)).trans (mul_nonneg hk ha)
  rw [min_eq_right l]
  linarith only [h,min_le_right k x,mul_le_mul_of_nonneg_right l ha]

theorem clipped_ratio_bound {k x y a : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a)
    (h : x ≤ (1+a)*y) (g : y ≤ (1+a)*x) :
    |min k x - min k y| ≤ k*a :=
  abs_sub_le_iff.mpr ⟨clipped_ratio_step hk ha h,clipped_ratio_step hk ha g⟩

theorem defectInput_bound (P Q : BackgroundScale) {a : ℝ} (ha : 0 ≤ a)
    (h : P.S ≤ (1+a)*Q.S) (g : Q.S ≤ (1+a)*P.S) (x : C2) :
    ‖defectInput P.S x - defectInput Q.S x‖ ≤ 3*a := by
  have sp := P.hS
  have tp := Q.hS
  have p1 : P.S ≤ 1 := by have := P.fit;linarith only [this,core_sq_le]
  have q1 : Q.S ≤ 1 := by have := Q.fit;linarith only [this,core_sq_le]
  have rp := radiusSq_nonneg x
  let r := radiusSq x
  have b : |min 1 (P.S/r) - min 1 (Q.S/r)| ≤ 1*a := by
    apply clipped_ratio_bound zero_le_one ha
    · rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right h rp
    · rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right g rp
  have c : |min 3 (r/P.S) - min 3 (r/Q.S)| ≤ 3*a := by
    apply clipped_ratio_bound (by norm_num) ha
    · rw [←mul_div_assoc,div_le_div_iff₀ sp tp]
      exact (mul_le_mul_of_nonneg_left g rp).trans_eq (by unfold r;ring)
    · rw [←mul_div_assoc,div_le_div_iff₀ tp sp]
      exact (mul_le_mul_of_nonneg_left h rp).trans_eq (by unfold r;ring)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  fin_cases i
  · change |P.S-Q.S| ≤ _
    rw [abs_le]
    constructor <;> nlinarith only [ha,h,g,mul_le_mul_of_nonneg_right p1 ha,
      mul_le_mul_of_nonneg_right q1 ha]
  · exact b.trans (by linarith)
  · exact c
  · change |min 3 (r/modeShell) - min 3 (r/modeShell)| ≤ _
    rw [sub_self,abs_zero]
    positivity
  · change |collarProfile modeShell x - collarProfile modeShell x| ≤ _
    rw [sub_self,abs_zero]
    positivity

theorem axisDefect_relative :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P Q : BackgroundScale, P.S^4 = P.a → Q.S^4 = Q.a →
      P.S < modeShell → Q.S < modeShell → ∀ a : ℝ, 0 ≤ a →
      P.S ≤ (1+a)*Q.S → Q.S ≤ (1+a)*P.S → ∀ x : C2,
        |axisDefect P modeShell x| ≤ K ∧
        |axisDefect P modeShell x - axisDefect Q modeShell x| ≤ 3*K*a := by
  obtain ⟨K,kp,bd⟩ := defectProfile_uniform
  refine ⟨K,kp,?_⟩
  intro P Q e f h g a ha p q x
  rw [defectProfile_eq e h,defectProfile_eq f g]
  obtain ⟨l,r⟩ := bd P Q x
  exact ⟨l,r.trans ((mul_le_mul_of_nonneg_left (defectInput_bound P Q ha p q x) kp).trans_eq
    (by ring))⟩


theorem magnitude_add_bound (x y : Period) : magnitude (x+y) ≤ magnitude x + magnitude y := by
  have e (v : Period) : v ⬝ᵥ v = (magnitude v)^2 := by
    rw [magnitude_sq,horizontal_sq,dotProduct,Fin.sum_univ_three]
    ring
  have xp : 0 ≤ magnitude x := Real.sqrt_nonneg _
  have yp : 0 ≤ magnitude y := Real.sqrt_nonneg _
  have cross : x ⬝ᵥ y ≤ magnitude x * magnitude y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,←e,←e]
    simpa only [dotProduct,sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  apply le_of_sq_le_sq _ (by positivity)
  rw [←e,add_dotProduct,dotProduct_add,dotProduct_add,e,e,dotProduct_comm y x]
  linarith only [cross]

variable {P : BackgroundScale} {R m D δ : ℝ} {s t : ModeSlice P R}

theorem ModeSlice.band_magnitude (s : ModeSlice P R) (mp : 0 < m) (h : s.inBand m D) (b : Tip) :
    Real.pi*m^2*(R^8)^2 ≤ magnitude (s.p b) ∧ magnitude (s.p b) ≤ Real.pi*D^2*(R^8)^2 := by
  rw [←(s.realises b).2.1,mul_assoc,mul_assoc Real.pi (D^2),←mul_pow,←mul_pow]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h b).1 2) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (s.M.tip b).scale.ha.le (h b).2 2) Real.pi_pos.le⟩

theorem ModeSlice.shell_relative (mp : 0 < m) (h : t.inBand m D)
    (dp : 0 ≤ δ) (d : ‖s.p - t.p‖ ≤ δ * (R^8)^2) (b : Tip) :
    (s.M.tip b).scale.S ≤ (1 + 2/(Real.pi*m^2)*δ) * (t.M.tip b).scale.S := by
  let k := 2/(Real.pi*m^2)*δ
  have kp : 0 ≤ k := by unfold k; positivity
  have diff : magnitude (s.p b - t.p b) ≤ 2 * (δ * (R^8)^2) :=
    (mag_sup _).2.trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (s.p - t.p) b).trans d)
      (by norm_num))
  have dm : 2 * (δ * (R^8)^2) ≤ k * magnitude (t.p b) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (t.band_magnitude mp h b).1 kp)
    unfold k
    field_simp; exact le_rfl
  have le : magnitude (s.p b) ≤ (1+k) * magnitude (t.p b) := by
    have l := magnitude_add_bound (s.p b - t.p b) (t.p b)
    rw [sub_add_cancel] at l
    linarith only [l,diff,dm]
  have eq (w : ModeSlice P R) :
      magnitude (w.p b) = Real.pi*(w.M.tip b).scale.S^8 := by
    rw [←(w.realises b).2.1,←(w.realises b).2.2.1,←pow_mul]
  rw [eq,eq,mul_left_comm] at le
  have bd := (mul_le_mul_iff_right₀ Real.pi_pos).mp le
  have one : 1+k ≤ (1+k)^8 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 1+k by linarith) (by decide : 1 ≤ 8)
  have sp := (t.M.tip b).scale.hS
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity : 0 ≤ (1+k) * (t.M.tip b).scale.S)
  rw [mul_pow]
  exact bd.trans (mul_le_mul_of_nonneg_right one (by positivity))

end Ricci5.Kummer.Forms.IndependentMarking
