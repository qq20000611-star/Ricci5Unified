import Ricci5.KummerKatoLower
import Ricci5.EguchiHansonNormalTest

/-! # Divergence of a radial test vector on the complete unit instanton -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kato

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest
variable {u v : ℝ → ℝ}

def radial (u : ℝ → ℝ) (x : Space4) := u (x 0)
def axial (v : ℝ → ℝ) (x : Space4) : Space4 := Pi.single 0 (v (x 0))
def raised (v : ℝ → ℝ) (r : ℝ) := v r * speed 1 r

theorem radial_diff (h : HasDerivAt u a (x 0)) :
    DifferentiableAt ℝ (radial u) x :=
  (h.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : Fin 4 => ℝ) 0 x)).differentiableAt

theorem axial_diff (h : HasDerivAt u a (x 0)) : VD (axial u) x := by
  intro i
  by_cases e : i = 0
  · simpa only [axial,e,Pi.single_eq_same,radial] using! radial_diff (x:=x) h
  simp [axial,Pi.single_eq_of_ne e]

theorem radial_dir (m : x ∈ chart 1) (h : HasDerivAt u a (x 0)) (i : Fin 4) :
    dir 1 i (radial u) x = a * (speed 1 (x 0) * (Pi.single i (1:ℝ) : Space4) 0) := by
  have d := dir_comp (f:=fun z : Space4 => z 0) h
    (differentiableAt_apply (𝕜:=ℝ) (0:Fin 4) x) i
  have r : dir 1 i (fun z : Space4 => z 0) x = frameDirection 1 x i 0 := by
    rw [dir,(hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : Fin 4 => ℝ) 0 x).fderiv]
    rfl
  rw [r,frameDirection_radial one_pos m] at d
  exact d

theorem radial_gradient (m : x ∈ chart 1) (h : HasDerivAt u (v (x 0)) (x 0)) :
    grad (radial u) x = axial (raised v) x := by
  funext i
  rw [grad,radial_dir m h,axial,raised]
  by_cases j : i=0
  · simp [j]
  simp [j,Ne.symm j]

theorem axial_div (m : x ∈ chart 1) (h : HasDerivAt u a (x 0)) :
    divergence 1 (axial u) x = a*speed 1 (x 0) +
      (2*radialRate 1 (x 0) + longRate 1 (x 0))*u (x 0) := by
  have zero (i : Fin 3) : dir 1 i.succ (fun y => axial u y i.succ) x = 0 := by
    simp [dir,axial]
  have d : dir 1 0 (fun y => axial u y 0) x = a*speed 1 (x 0) := by
    simp only [axial,Pi.single_eq_same]
    change dir 1 0 (radial u) x = _
    rw [radial_dir m h,Pi.single_eq_same,mul_one]
  have k (j : Fin 3) : vecNabla 1 (axial u) j.succ x j.succ = rate 1 j (x 0) * u (x 0) := by
    rw [vecNabla,Pi.add_apply,zero,zero_add,axial,Matrix.mulVec_single,frameConnection,Fin.cases_succ]
    fin_cases j <;> simp [generator,quaternionMatrix,mul_comm]
  rw [divergence,Fin.sum_univ_succ]
  simp only [k]
  rw [vecNabla,Pi.add_apply,d]
  simp [frameConnection,Fin.sum_univ_three,rate]
  ring

end Ricci5.Kato
