import Ricci5.EguchiHansonPhysicalObservation

/-! Testing against the supported multipliers only sees a fixed annulus
on the unit-scale chart. On this annulus the other cutoff is exactly one. -/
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


def annulus := {x : OpenChart | distanceR 1 x∈Ioo (3/2) (7/2)}
def bump (h1 : (0:ℝ)<1) (x : OpenChart) := (shellCutoff h1).val (distanceR 1 x)
def profileNorm (x : OpenChart) := ‖modeField 1 0 x‖
def referenceEnergy (h1 : (0:ℝ)<1) (x : OpenChart) := bump h1 x*(profileNorm x)^2
def mass (h1 : (0:ℝ)<1) := radialModelMass 1 (fun r => (shellCutoff h1).val r)

theorem profile_eq (i) (x) : ‖modeField 1 i x‖=profileNorm x := by
  rw [profileNorm,mode_size,mode_size]

theorem profile_nn (x) : 0≤profileNorm x := norm_nonneg _

theorem bump_range (h1 : (0:ℝ)<1) (x) : bump h1 x∈Icc 0 1 :=
  (shellCutoff h1).range _ (distanceR_gt h1 x)

theorem bump_zero (h1 : (0:ℝ)<1) {x} (e : x∉annulus) : bump h1 x=0 := by
  apply shellCutoff_zero
  change ¬ (3/2<distanceR 1 x ∧ distanceR 1 x<7/2) at e
  simp only [mul_one]
  exact (not_and_or.mp e).imp le_of_not_gt le_of_not_gt

theorem cut_one (ha : 0<a) {R : ℝ} (r : 7*a≤R) {x : OpenChart} (m : x∈annulus) :
    momentCut a R x=1 := by
  apply Ricci5.Kummer.Radial.cutoff_inner
  rw [distance_scale]
  apply (div_le_one (by linarith : 0<R)).mpr
  have e : distanceR 1 x<7/2 := m.2
  linarith only [mul_lt_mul_of_pos_left e ha,r]

theorem mass_lower_bound (h1 : (0:ℝ)<1) : shellMass≤mass h1 := by
  have h := mass_lower h1 (d:=.one 1) (e:=shellCutoff h1)
    (fun _ _ => rfl) (fun _ m => shellCutoff_one h1 ⟨m.1.le,m.2⟩)
  simpa only [RadialCutoff.one,one_mul] using! h

theorem mass_pos (h1 : (0:ℝ)<1) : 0<mass h1 := shellMass_pos.trans_le (mass_lower_bound h1)

theorem energy_nn (h1 : (0:ℝ)<1) (x) : 0≤referenceEnergy h1 x :=
  mul_nonneg (bump_range h1 x).1 (sq_nonneg _)

theorem energy_integrable (h1 : (0:ℝ)<1) : Integrable (referenceEnergy h1) (chartVol h1) := by
  have b : Measurable (bump h1) := (shellCutoff h1).measurable.comp (distanceR_meas 1)
  have p : Continuous profileNorm := (mode_cont h1 0).norm
  have u := mode_mem h1 0
  refine ((memLp_two_iff_integrable_sq_norm u.aestronglyMeasurable).mp u).mono'
    (b.mul (p.measurable.pow_const 2)).aestronglyMeasurable ?_
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (energy_nn h1 x)]
  exact mul_le_of_le_one_left (sq_nonneg _) (bump_range h1 x).2

theorem ref_matrix (h1 : (0:ℝ)<1) :
    Matrix.of (fun i j => ∫ x, bump h1 x*⟪modeField 1 i x,modeField 1 j x⟫ ∂chartVol h1)=
      mass h1 • (1 : PeriodMatrix) := by
  have h := (PhysicalTests.coreGram h1).symm.trans
    (testLp_matrix h1 (.one 1) (shellCutoff h1))
  simpa only [PhysicalTests.coreMode,real_inner_smul_right,bump,mass,
    RadialCutoff.one,one_mul] using h

theorem energy_mass (h1 : (0:ℝ)<1) :
    (∫ x, referenceEnergy h1 x ∂chartVol h1)=mass h1 := by
  have r := congrArg (fun A : PeriodMatrix => A 0 0) (ref_matrix h1)
  simpa only [Matrix.of_apply,real_inner_self_eq_norm_sq,Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,mul_one,referenceEnergy,profileNorm] using r

end ShellTests

end Ricci5.EguchiHanson.Link
