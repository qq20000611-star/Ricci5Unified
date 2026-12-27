import Ricci5.KummerAnnularInverse
import Ricci5.KummerLiftRadius
import Ricci5.KummerLiftBall
import Ricci5.KummerModelVariation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A normalized cone patch uses the given lift at the first point,
including its sign. The covector map uses the derivative of the
unnormalized lift, while point differences carry the inverse scale. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem cone_bounds :
    ∃ θ M : ℝ, 0 < θ ∧ 0 < M ∧ ∀ {p : C2} {h t : ℝ} {x z : E} {i : Bool} {q : C2},
      0 < h → h ≤ 1 → h ≤ capTestRadius p → x ∈ closedBall (0:E) h →
      1 ≤ t → flatNorm q = 1 → lead i q ≠ 0 →
      CenteredCap.location p x = encodeFlat i (t • q) → ‖x-z‖ < θ*h →
      ∃ (w : C2) (D G : C2 →L[ℂ] C2), lead i (t • q) ≠ 0 ∧ lead i w ≠ 0 ∧
        CenteredCap.location p z = encodeFlat i w ∧
        (fderiv ℂ (encodeFlat i) (t • q)).comp D = (CenteredCap.adapted p).tangent ∧
        (fderiv ℂ (encodeFlat i) w).comp G = (CenteredCap.adapted p).tangent ∧
        ‖D‖ ≤ M ∧ h*‖D-G‖ ≤ M*‖x-z‖ ∧ h*‖coord q - coord (t⁻¹ • w)‖ ≤ M*‖x-z‖ := by
  obtain ⟨ρ,hr,hr1,away⟩ := lift_radius
  obtain ⟨M,hm,lifted⟩ := lift_ball
  obtain ⟨θ,K,ht,hk,control⟩ := model_variation hr hm
  refine ⟨θ,K,ht,hk,?_⟩
  intro p h t x z i q hh one small hx scale unit nz center close
  have tp := zero_lt_one.trans_le scale
  have leadq : lead i (t • q) ≠ 0 := by
    rw [show lead i (t • q) = t • lead i q by cases i <;> rfl]
    exact smul_ne_zero tp.ne' nz
  have base : 1 ≤ radiusSq (CenteredCap.location p x) := by
    rw [center,(encode_pullbacks i leadq).1,Annular.flatNorm_scale,unit,mul_one]
    exact one_le_pow₀ scale
  obtain ⟨F,orig,chart⟩ := lifted small hx (mul_le_of_le_one_left hh.le hr1) leadq center
    (away hh one small hx base)
  obtain ⟨mem,est⟩ := control hh one close
  let X := ComplexChart.physical x
  let Z := ComplexChart.physical z
  have atX := (chart X (mem_ball_self (mul_pos hr hh))).2.2.1
  rw [orig] at atX
  obtain ⟨ln,eq,atZ,_⟩ := chart Z mem
  obtain ⟨val,osc,move⟩ := est F (fderiv ℂ F) (by
    intro y hy
    obtain ⟨_,_,_,d,d',b⟩ := chart y hy
    exact ⟨d,b,d',b⟩)
  refine ⟨F Z,fderiv ℂ F X,fderiv ℂ F Z,leadq,ln,eq,atX,atZ,val,osc,?_⟩
  have eqv : coord q - coord (t⁻¹ • F Z) = t⁻¹ • (coord (F X) - coord (F Z)) := by
    unfold X
    rw [orig,smul_sub,← map_smul,inv_smul_smul₀ tp.ne',map_smul]
  rw [eqv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tp)]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ scale)) hh.le).trans move

end Ricci5.Kummer.RealGeometry
