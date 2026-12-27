import Ricci5.EguchiHansonPhysicalLimit
import Ricci5.PeriodCompactness

/-! A compactly supported multiplier family and the actual three by three
matrix of the physical tests. Only field convergence and power bounds
are used to prove matrix convergence and uniform inverse bounds. -/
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
open Ricci5.CapMoments

open Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator
variable {h1 : (0:ℝ)<1}

theorem inverse_four_mem (h1 : (0:ℝ)<1) {C : ℝ} (h : 0≤C) :
    MemLp (fun x => C/(distanceR 1 x)^4) 2 (chartVol h1) := by
  have m := envelope_integrable (σ:=2) h1 (by norm_num) h
  apply m.ae_eq
  apply ae_of_all
  intro x
  have p := h1.trans (distanceR_gt h1 x)
  change C*(distanceR 1 x)^(-((2:ℝ)+2))=C/(distanceR 1 x)^4
  rw [Real.rpow_neg p.le,show (2:ℝ)+2=(↑(4:ℕ) : ℝ) by norm_num,Real.rpow_natCast,div_eq_mul_inv]

namespace PhysicalTests

def insert (p : PhysicalTests h1) (n) (i : Fin 3) (x : OpenChart) :=
  (shellCutoff h1).val (distanceR 1 x) • p.Z n i x

def gram (p : PhysicalTests h1) (n : ℕ) : PeriodMatrix :=
  Matrix.of (fun i j => physicalMoment (p.radius n) (p.R n) (p.J n) (p.Z n i) (p.insert n j))

theorem gram_eq (p : PhysicalTests h1) (n) :
    p.gram n=Matrix.of (fun i j => ∫ x, ⟪p.test n i x,p.insert n j x⟫ ∂chartVol h1) := by
  funext i j
  exact (by simpa only [one_smul,one_mul] using!
    (scaled_pairing (p.radius n) h1 (p.R n) 1 (p.J n) (p.Z n i) (p.insert n j)).symm)

theorem insert_meas (p : PhysicalTests h1) (n i) :
    AEStronglyMeasurable (p.insert n i) (chartVol h1) :=
  ((shellCutoff h1).measurable.comp (distanceR_meas 1)).aestronglyMeasurable.smul (p.mode_meas n i)

theorem insert_bound (p : PhysicalTests h1) (n i) :
    ∀ᵐ x ∂chartVol h1, ‖p.insert n i x‖≤p.Q/(distanceR 1 x)^4 := by
  filter_upwards [p.mode_size_bound n i] with x h
  have b := (shellCutoff h1).range _ (distanceR_gt h1 x)
  rw [insert,norm_smul,Real.norm_eq_abs,abs_of_nonneg b.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) b.2).trans h

def coreMode (h1 : (0:ℝ)<1) (i : Fin 3) (x : OpenChart) :=
  (shellCutoff h1).val (distanceR 1 x) • modeField 1 i x

theorem insert_limit (p : PhysicalTests h1) (i) :
    ∀ᵐ x ∂chartVol h1, Tendsto (fun n => p.insert n i x) atTop (𝓝 (coreMode h1 i x)) := by
  filter_upwards [p.mode_limit i] with x h
  exact tendsto_const_nhds.smul h

theorem coreGram (h1 : (0:ℝ)<1) :
    pairingMatrix (testLp h1 (.one 1)) (testLp h1 (shellCutoff h1))=
      Matrix.of (fun i j => ∫ x, ⟪modeField 1 i x,coreMode h1 j x⟫ ∂chartVol h1) := by
  funext i j
  change ⟪testLp h1 _ i,testLp h1 _ j⟫=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testLp_eq h1 (.one 1) i,testLp_eq h1 (shellCutoff h1) j] with x u v
  simp only [u,v]
  simp only [testMode,RadialCutoff.one,one_pow,inv_one,one_smul,coreMode]

theorem gram_limit (p : PhysicalTests h1) :
    Tendsto p.gram atTop (𝓝 (pairingMatrix (testLp h1 (.one 1)) (testLp h1 (shellCutoff h1)))) := by
  rw [coreGram,show p.gram=_ from funext p.gram_eq]
  have b := (inverse_four_mem h1 (mul_nonneg p.density_const p.mode_const)).integrable_mul
    (inverse_four_mem h1 p.mode_const)
  refine integrated_matrix_tendsto p.test p.insert _ _ _ (fun n i j =>
    (p.measurable n i).inner (p.insert_meas n j)) (fun _ _ => b) ?_ p.test_limit p.insert_limit
  intro n i j
  filter_upwards [p.test_bound n i,p.insert_bound n j] with x q m
  exact mul_le_mul q m (norm_nonneg _) ((norm_nonneg _).trans q)

theorem gram_inverse (p : PhysicalTests h1) :
    ∀ᶠ n in atTop, (p.gram n).det≠0 ∧ ‖(p.gram n)⁻¹‖≤2/shellMass :=
  eventually_test_inverse h1 (d:=.one 1) (e:=shellCutoff h1) (fun _ _ => rfl)
    (fun _ m => shellCutoff_one h1 ⟨m.1.le,m.2⟩) p.gram_limit

end PhysicalTests

end Ricci5.EguchiHanson.Link
