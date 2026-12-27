import Ricci5.KummerEpochFrame

/-! # Differentiating the two-jet of a varying period curve -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Epoch

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Sheet Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Balance (Data Axial)
open Render (Material)
open Upgrade (slide)
open Pencil (along first second ticks data)
variable {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] {f : Spin × C2 → W₀}

open Kummer.Residual (q Lin)
abbrev Args := (Spin × C2) × Spin

def path (u : Stroke) (p : Room) : Args := ((u.curve p.1,p.2),u.tangent p.1)
def push (b : Spin) : Room →L[ℝ] Spin × C2 :=
  ((Residual.q (X:=C2)).smulRight b).prod (ContinuousLinearMap.snd ℝ ℝ C2)
def lift (f : Spin × C2 → W₀) (a : Args) : Room →L[ℝ] W₀ :=
  (fderiv ℝ f a.1).comp (push a.2)

omit [FlatShape] in
theorem path_deriv (u : Stroke) (p : Room) :
    HasFDerivAt (path u) ((push (u.tangent p.1)).prod
      ((Residual.q (X:=C2)).smulRight u.bend)) p := by
  have a := (u.curve_rate p.1).hasFDerivAt.comp (f:=Prod.fst) p (hasFDerivAt_fst (𝕜:=ℝ) (p:=p))
  exact (a.prodMk (ContinuousLinearMap.snd ℝ ℝ C2).hasFDerivAt).prodMk (Sheet.tangent_deriv u p)

omit [FlatShape] in
theorem path_diff (g : DifferentiableAt ℝ f (path u p).1) :
    HasFDerivAt (along f u) (lift f (path u p)) p :=
  g.hasFDerivAt.comp p (path_deriv u p).fst

omit [FlatShape] in
theorem path_zero (u : Stroke) (x : C2) : path u (0,x) = ((u.value,x),u.slope) := by
  simp [path]

omit [FlatShape] in
theorem lift_diff (g : ContDiffAt ℝ ∞ f (u.value,x)) :
    DifferentiableAt ℝ (lift f) ((u.value,x),u.slope) := by
  have d : DifferentiableAt ℝ (fderiv ℝ f) (u.value,x) :=
    (g.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
  have e : DifferentiableAt ℝ (fun a : Args => fderiv ℝ f a.1) ((u.value,x),u.slope) :=
    d.comp (f:=Prod.fst) ((u.value,x),u.slope) differentiableAt_fst
  have h : push = fun b => (ContinuousLinearMap.inl ℝ Spin C2).comp
        ((Residual.q (X:=C2)).smulRight b) +
      (ContinuousLinearMap.inr ℝ Spin C2).comp (ContinuousLinearMap.snd ℝ ℝ C2) := by
    funext b
    apply ContinuousLinearMap.ext
    intro p
    simp [push]
  unfold lift
  rw [h]
  fun_prop

omit [FlatShape] in
theorem first_eq (g : ContDiffAt ℝ ∞ f (u.value,x)) :
    first f u x = lift f ((u.value,x),u.slope) := by
  have d : DifferentiableAt ℝ f (path u (0,x)).1 := by
    rw [path_zero]
    exact g.differentiableAt (by simp)
  rw [Pencil.first,(path_diff d).fderiv,path_zero]

omit [FlatShape] in
theorem second_eq (g : ContDiffAt ℝ ∞ f (u.value,x)) (p : Room) :
    second f u x p = fderiv ℝ (lift f) ((u.value,x),u.slope)
      ((push u.slope p),p.1 • u.bend) := by
  have e : DifferentiableAt ℝ (lift f) (path u (0,x)) := by
    rw [path_zero]
    exact lift_diff g
  have h := e.hasFDerivAt.comp _ (path_deriv u (0,x))
  have k : fderiv ℝ (along f u) =ᶠ[𝓝 (0,x)] lift f ∘ path u := by
    have t := (path_deriv u (0,x)).fst.continuousAt.tendsto
    rw [path_zero] at t
    filter_upwards [t.eventually (Pencil.differentiable_near g)]
      with y b using (path_diff (u:=u) (p:=y) b).fderiv
  rw [Pencil.second,k.fderiv_eq,h.fderiv,path_zero]
  simp only [ContinuousLinearMap.comp_apply,Stroke.slope_zero]
  rfl

end Ricci5.Epoch
