import Ricci5.EguchiHansonGramShell

/-! Local data for the physical moment matrix. No convergence of
fields or of densities is needed outside the multiplier annulus. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator
namespace ShellTests
variable {h1 : (0:ℝ)<1}


structure Data (h1 : (0:ℝ)<1) where
  J : OpenChart → ℝ
  Z : Fin 3 → OpenChart → Columns
  measurable : AEStronglyMeasurable J (chartVol h1)
  field : ∀ i, AEStronglyMeasurable (Z i) (chartVol h1)
  jac : ∀ᵐ x ∂chartVol h1, x∈annulus → |J x|≤2
  modes : ∀ i, ∀ᵐ x ∂chartVol h1, x∈annulus → ‖Z i x‖≤2*profileNorm x

namespace Data

def reference (h1 : (0:ℝ)<1) : Data h1 where
  J _ := 1
  Z := modeField 1
  measurable := aestronglyMeasurable_const
  field i := (mode_cont h1 i).aestronglyMeasurable
  jac := ae_of_all _ (by intro _ _; norm_num)
  modes i := ae_of_all _ fun x _ => by rw [profile_eq]; linarith [profile_nn x]

def entry (p : Data h1) (i j : Fin 3) (x : OpenChart) :=
  bump h1 x*(p.J x*⟪p.Z i x,p.Z j x⟫)

def gram (p : Data h1) : PeriodMatrix :=
  Matrix.of (fun i j => ∫ x, p.entry i j x ∂chartVol h1)

def physical (p : Data h1) (ha : 0<a) (R : ℝ) : PeriodMatrix :=
  Matrix.of (fun i j => physicalMoment ha R p.J (p.Z i) (fun x => bump h1 x • p.Z j x))

theorem physical_eq (p : Data h1) (ha : 0<a) {R : ℝ} (r : 7*a≤R) :
    p.physical ha R=p.gram := by
  funext i j
  rw [physical,gram,Matrix.of_apply,Matrix.of_apply,physicalMoment,normalized_integral ha h1]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [entry,real_inner_smul_right]
  by_cases m : x∈annulus
  · rw [cut_one ha r m]
    ring
  · rw [bump_zero h1 m]
    ring

theorem reference_gram (h1 : (0:ℝ)<1) :
    (reference h1).gram=mass h1 • (1 : PeriodMatrix) := by
  simpa only [gram,entry,reference,one_mul] using! ref_matrix h1

theorem bound (p : Data h1) (i j) :
    ∀ᵐ x ∂chartVol h1, ‖p.entry i j x‖≤8*referenceEnergy h1 x := by
  filter_upwards [p.jac,p.modes i,p.modes j] with x a b c
  by_cases m : x∈annulus
  · have v := (bump_range h1 x).1
    have u := profile_nn x
    rw [entry,Real.norm_eq_abs,abs_mul,abs_of_nonneg v,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (a m) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (b m) (c m) (norm_nonneg _) (by positivity))) (abs_nonneg _) (by norm_num)) v)
    unfold referenceEnergy
    exact le_of_eq (by ring)
  · simp [entry,referenceEnergy,bump_zero h1 m]

theorem integrable (p : Data h1) (i j) : Integrable (p.entry i j) (chartVol h1) := by
  have m : Measurable (bump h1) := (shellCutoff h1).measurable.comp (distanceR_meas 1)
  exact ((energy_integrable h1).const_mul 8).mono'
    (m.aestronglyMeasurable.mul (p.measurable.mul ((p.field i).inner (p.field j)))) (p.bound i j)

end Data

end ShellTests

end Ricci5.EguchiHanson.Link
