import Ricci5.KummerMountNatural
import Ricci5.KummerPencilExpansion
import Ricci5.KummerRelabelNatural

/-! # Differentiating an axial jet through the phase bundle -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ribbon

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : X} {p : Spin × X} {u : Stroke} {b : Spin} {H : Sheet X} {K : Sheet W}
    {ψ : Spin × X → W} {f : Spin × X → E}
    {ι κ : Type*} [Fintype ι] [Fintype κ]

def pad (ψ : Spin × X → W) (p : Spin × X) := (p.1,ψ p)
def phase (u : Stroke) (p : Space X) := (u.curve p.1,p.2)
def slope (u : Stroke) (p : Space X) (v : Space X) := (v.1 • u.tangent p.1,v.2)

theorem phase_smooth (u : Stroke) : ContDiff ℝ ∞ (phase (X:=X) u) := by
  unfold phase Stroke.curve
  fun_prop

theorem phase_d (u : Stroke) (v y : Space X) :
    fderiv ℝ (phase u) v y = slope u v y := by
  have d := ((u.curve_rate v.1).hasFDerivAt.comp v
    (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt).prodMk (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt
  exact DFunLike.congr_fun d.fderiv y

theorem along_d {v : Space X} (a : DifferentiableAt ℝ f (phase u v)) (y : Space X) :
    fderiv ℝ (along f u) v y = fderiv ℝ f (phase u v) (slope u v y) := by
  change fderiv ℝ (f ∘ phase u) v y = _
  rw [fderiv_comp _ a ((phase_smooth u).differentiable (by simp) v),
    ContinuousLinearMap.comp_apply,phase_d]

@[simp] theorem phase_zero (u : Stroke) (x : X) : phase u (0,x) = (u.value,x) := by simp [phase]

theorem first_eq (a : DifferentiableAt ℝ f (u.value,x)) (y : Space X) :
    first f u x y = fderiv ℝ f (u.value,x) (y.1 • u.slope,y.2) := by
  rw [first,along_d (by simpa using a),phase_zero,slope,Stroke.slope_zero]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ W]

def flow (H : Sheet X) (p : Spin × X) (w : Spin) := (w,H.lift p w)

def curl (H : Sheet X) (p : Spin × X) (w t : Spin) :=
  fderiv ℝ H.lift p (flow H p w) t - fderiv ℝ H.lift p (flow H p t) w

end Ricci5.Ribbon
