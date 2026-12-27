import Ricci5.KummerKatoConstant

/-! # Rigidity of a static quaternionic block with inverse-linear decay -/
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

def amplitude (H : FrameJet.Field) (x : Space4) := H x 3 0 * x 0 ^ 4

theorem Static.factor (p : Static H C) (m : y ∈ regularBox 1) :
    H (coords y) = amplitude H (coords y) • pole (coords y) := by
  have h : 0 < coords y 0 := zero_lt_one.trans m.1
  rw [pole,amplitude,smul_smul]
  refine (p.direction m).trans ?_
  congr 1
  field_simp

theorem Static.amplitude_zero (p : Static H C) (m : y ∈ regularBox 1) :
    grad (amplitude H) (coords y) = 0 := by
  have g : H =ᶠ[𝓝 (coords y)] fun x => amplitude H x • pole x := by
    have c : Continuous euler := by unfold euler; fun_prop
    have q : euler (coords y) ∈ regularBox 1 := m
    filter_upwards [c.continuousAt.eventually ((open_box 1).mem_nhds q)] with z h
    have u : coords (euler z) = z := by funext i; fin_cases i <;> rfl
    simpa only [u] using p.factor h
  apply pole_rigid (coords_chart m)
  · exact (FD_of_C2 (p.normal.some.tensor.c2 m) 3 0).mul
      ((differentiableAt_apply (𝕜:=ℝ) (0:Fin 4) (coords y)).pow 4)
  rw [← p.div_zero m]
  funext j
  simp only [delta,frameNabla_germ 1 g]

theorem Static.classify (p : Static H C) :
    ∃ a : ℝ, ∀ y ∈ regularBox 1, H (coords y) = (a / y.1^4) • generator 2 := by
  obtain ⟨a,q⟩ := box_const (f:=amplitude H) (fun y m =>
    (FD_of_C2 (p.normal.some.tensor.c2 m) 3 0).mul
      ((differentiableAt_apply (𝕜:=ℝ) (0:Fin 4) (coords y)).pow 4)) (fun _ m => p.amplitude_zero m)
  refine ⟨a,fun y m => ?_⟩
  rw [p.factor m,q y m,pole,smul_smul,show coords y 0 = y.1 from rfl,mul_one_div]

end Ricci5.Kato
