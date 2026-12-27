import Ricci5.EguchiHansonTestGraph

/-! The insertion functions and their exact three-by-three testing
matrix in the same L² space as the transverse operator. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet AngularForms.RadialTest
open Ricci5.PeriodMoments.QuaternionFrame
variable {a R b : ℝ}
namespace ShellTests

open Ricci5.PeriodMoments
variable {h1 : (0:ℝ)<1}

theorem insertion_mem (ha : 0<a) (h1 : (0:ℝ)<1) (i : Fin 3) :
    MemLp (fun y => bump h1 y • modeField a i y) 2 (chartVol ha) := by
  have c : Continuous (bump h1) := (shellCutoff_smooth h1).continuous.comp (radius_cont h1)
  apply (mode_mem ha i).of_le ((c.smul (mode_cont ha i)).aestronglyMeasurable)
  apply ae_of_all
  intro y
  change ‖bump h1 y • modeField a i y‖≤‖modeField a i y‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (bump_range h1 y).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (bump_range h1 y).2

def insertion (ha : 0<a) (h1 : (0:ℝ)<1) (i : Fin 3) : Fibre ha :=
  (insertion_mem ha h1 i).toLp _

theorem insertion_rep (ha : 0<a) (h1 : (0:ℝ)<1) (i) :
    insertion ha h1 i=ᵐ[chartVol ha] (fun y => bump h1 y • modeField a i y) :=
  (insertion_mem ha h1 i).coeFn_toLp

theorem density_rep (ha : 0<a) (R : ℝ) (i) :
    density ha R i=ᵐ[chartVol ha] (fun y => (a^4)⁻¹ • (momentCut a R y • modeField a i y)) := by
  filter_upwards [trial_rep ha R i,Lp.coeFn_smul ((a^4)⁻¹) (trial ha R i)] with x e f
  rw [density,f,Pi.smul_apply,←e]
  rfl

theorem model_gram (ha : 0<a) (h1 : (0:ℝ)<1) (sep : 7*a≤R) :
    pairingMatrix (density ha R) (insertion ha h1)=mass h1 • (1 : PeriodMatrix) := by
  rw [←Data.reference_gram h1,←Data.physical_eq (Data.reference h1) ha sep]
  funext i j
  rw [pairingMatrix,Matrix.of_apply,L2.inner_def,Data.physical,Matrix.of_apply,
    physicalMoment,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [density_rep ha R i,insertion_rep ha h1 j] with y h g
  simp only [h,g,mode_scale ha,Data.reference,real_inner_smul_left,real_inner_smul_right,mul_one] <;> ring

theorem project_insertion (ha : 0<a) (h1 : (0:ℝ)<1) (sep : 7*a≤R)
    (v : Ricci5.PeriodMoments.Coeff) :
    testMap (density ha R) (synthesize (insertion ha h1) v)=mass h1 • v := by
  rw [test_synthesize,model_gram ha h1 sep,Matrix.smul_mulVec,Matrix.one_mulVec]

end ShellTests

end Ricci5.EguchiHanson.Link
