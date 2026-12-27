import Ricci5.KummerFoliationSandwich

/-! # Time-direction model determined just by the instantaneous area and angular speeds -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual EguchiHanson
open Spatial (form unit raw rawMode raiseRaw)
open ALE (Spin)
variable {H P : Space Space4 → Form Space4} {W : Space Space4 → Space4}
  {t u b : ℝ} {x y z : Space4} {p : Space Space4} {i j k : Fin 4}
  {V : ℝ → Spin} {B : ℝ → ℝ} {I : Type*} [Fintype I] {f : Frame Space4 I}

variable {U : Spin} {m : ℝ}

def lineAt (b m t : ℝ) := b + t*m
def fibreTime (b m : ℝ) (x : Space4) := fderiv ℝ (base (lineAt b m)) (0,x) axis
def timeShift (b : ℝ) (U : Spin) := motion (fun _ => b) (fun _ => U)
def timeD (b : ℝ) (U : Spin) (x : Space4) := fderiv ℝ (timeShift b U) (0,x)

theorem line_zero (b m : ℝ) : lineAt b m 0 = b := by simp [lineAt]
theorem line_has (b m : ℝ) : HasDerivAt (lineAt b m) m 0 := by
  simpa only [one_mul,lineAt] using! ((hasDerivAt_id (0:ℝ)).mul_const m).const_add b

theorem time_line (h : 0 < b) (y : x ∈ chart 0) (m : ℝ) (U : Spin) :
    Good (lineAt b m) (fun _ => U) (0,x) := by
  exact ⟨by change 0 < lineAt b m 0; rwa [line_zero],by unfold lineAt; fun_prop,contDiffAt_const,y⟩

theorem time_column (h : 0 < b) (y : x ∈ chart 0) (m : ℝ) (U : Spin) (v : Space4) :
    timeD b U x (up v) =
      fderiv ℝ (motion (lineAt b m) (fun _ => U)) (0,x) (up v) := by
  have u : Good (fun _ => b) (fun _ => U) (0,x) :=
    ⟨h,contDiffAt_const,contDiffAt_const,y⟩
  have e : leaf (timeShift b U) 0 = leaf (motion (lineAt b m) (fun _ => U)) 0 := by
    rw [timeShift,motion_leaf,motion_leaf,line_zero]
  exact (along (F:=timeShift b U) (u.spin.differentiableAt (by norm_num)) v).symm.trans
    ((congrArg (fun f => fderiv ℝ f x v) e).trans
      (along ((time_line h y m U).spin.differentiableAt (by norm_num)) v))

end Ricci5.Foliation
