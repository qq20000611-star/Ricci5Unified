import Ricci5.EguchiHansonBoltFlux
import Ricci5.EguchiHansonPeriodForm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The period solution in a compact radial variable, with its exact
normalization on the exceptional sphere. -/
noncomputable section
open Set MeasureTheory
namespace Ricci5.EguchiHanson.Link

def P (a s : ℝ) := a^2/4*(1-s^2)^4
def V (a s : ℝ) := 2*a^2*s*(1-s^2)^3

def refU (a : ℝ) : Family := fun s =>
  ![fun _ => 0, fun x => V a s*Real.cos x.1, fun _ => V a s]
def refB (a : ℝ) : Family := fun s =>
  ![fun _ => 0, fun _ => 0, fun x => P a s*Real.sin x.1]

theorem dP (a s : ℝ) : HasDerivAt (P a) (-V a s) s := by
  have d := ((((hasDerivAt_id' s).pow 2).const_sub 1).pow 4).const_mul (a^2/4)
  convert! d using 1
  all_goals try rfl
  unfold V
  norm_num
  ring

theorem ref_x (a s : ℝ) (i : Fin 3) (x : Angle) :
    dx (refU a s i) x=if i=1 then V a s*(-Real.sin x.1) else 0 := by
  fin_cases i <;> simp [dx,refU]
theorem ref_y (a s : ℝ) (i : Fin 3) (x : Angle) : dy (refU a s i) x=0 := by
  fin_cases i <;> simp [dy,refU]
theorem ref_z (a s : ℝ) (i : Fin 3) (x : Angle) : dz (refU a s i) x=0 := by
  fin_cases i <;> simp [dz,refU]

theorem ref_regular (a s : ℝ) : Regular (refU a s) where
  cont i := by fin_cases i <;> simp [refU] <;> fun_prop
  cx i := by fin_cases i <;> simp [funext (ref_x a s _)] <;> fun_prop
  cy i := by simp only [funext (ref_y a s i)]; exact continuousOn_const
  cz i := by simp only [funext (ref_z a s i)]; exact continuousOn_const
  x i x _ := by
    rw [ref_x]
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact (Real.hasDerivAt_cos x.1).const_mul (V a s)
    · exact hasDerivAt_const _ _
  y i x _ := by rw [ref_y]; fin_cases i <;> simp [refU] <;> exact hasDerivAt_const _ _
  z i x _ := by rw [ref_z]; fin_cases i <;> simp [refU] <;> exact hasDerivAt_const _ _
  seamY i _ _ _ _ := by fin_cases i <;> rfl
  seamZ i _ _ _ _ := by fin_cases i <;> rfl
  pole _ _ _ _ _ _ := by simp [refU,mul_comm]

theorem ref_cylinder (a : ℝ) : Cylinder (refU a) (refB a) where
  smooth s _ := ref_regular a s
  joint i := by fin_cases i <;> simp [refU,V] <;> fun_prop
  tangent i := by fin_cases i <;> simp [refB,P] <;> fun_prop
  x i := by fin_cases i <;> simp [ref_x,V] <;> fun_prop
  y i := by simp only [ref_y]; exact continuousOn_const
  z i := by simp only [ref_z]; exact continuousOn_const
  closed i x _ s _ := by
    fin_cases i <;> simp [exterior,refB,ref_x,ref_y,ref_z]
    all_goals first | exact hasDerivAt_const _ _ | simpa using (dP a s).mul_const (Real.sin x.1)

theorem ref_traces (a : ℝ) : Traces (refB a) where
  outer i _ _ := by fin_cases i <;> simp [refB,P]
  horizontal i hi _ _ := by fin_cases i <;> simp_all [refB]
  base _ _ _ _ _ _ := rfl

theorem ref_period (a : ℝ) : period (refB a)=Real.pi*a^2 := by
  have q (t : ℝ) : (∫ p in az, refB a 0 2 (t,p,0))=2*Real.pi*(a^2/4)*Real.sin t := by
    simp [refB,P,az,Real.volume_real_Icc,Real.pi_pos.le,smul_eq_mul]
    ring
  unfold period
  simp_rw [q]
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le,integral_sin]
  norm_num
  <;> ring

end Ricci5.EguchiHanson.Link
