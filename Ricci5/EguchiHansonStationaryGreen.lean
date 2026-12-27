import Ricci5.EguchiHansonMetricStokes
import Ricci5.EguchiHansonGreenIdentity
import Ricci5.EguchiHansonStationaryTest

/-! The weak squared cutoff identity follows from the local second
order equation, the trace conditions and integrable flux derivatives. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
open scoped Quaternion RealInnerProductSpace
open Ricci5.Kummer.Radial
variable {a : ℝ} {H : Field}

def asQ (w : Space4) : ℍ := ⟨w 0,w 1,w 2,w 3⟩

theorem test_dot (w u : Space4) (c d : ℝ) :
    ⟪asQ w,c • asQ w+d • asQ u⟫=(c • w+d • u) ⬝ᵥ w := by
  simp [Quaternion.inner_def,asQ,dotProduct,Fin.sum_univ_four]
  <;> ring

def divergenceForm (a : ℝ) (H : Field) (y : EulerShell) := asQ (delta a H (coords y))
def radialTerm (a : ℝ) (H : Field) (y : EulerShell) := asQ (radialSymbol a H (coords y))

def cut2 (n : ℕ) (t : ℝ) := cutoff (t/(n+1:ℝ))^2

theorem cut2_derivative (n : ℕ) (y : EulerShell) :
    HasDerivAt (cut2 n) (2*exhaust n y*exhaustSlope n y) y.1 := by
  simpa using! (exhaust_hasDerivAt n y).pow 2

def testFlux (a : ℝ) (H : Field) (n : ℕ) :=
  flux (fun x => cut2 n (x 0) • H x) (delta a H)

theorem testFlux_diff (ha : 0<a) {y : EulerShell} (m : y∈regularBox a)
    (h : C2 H (coords y)) (n : ℕ) : VD (testFlux a H n) (coords y) := by
  have df : DifferentiableAt ℝ (fun x : Space4 => cut2 n (x 0)) (coords y) :=
    DifferentiableAt.comp (g:=cut2 n) (f:=fun x : Space4 => x 0) (coords y)
      (show DifferentiableAt ℝ (cut2 n) (coords y 0) from (cut2_derivative n y).differentiableAt)
      (differentiableAt_apply (𝕜:=ℝ) (0 : Fin 4) (coords y))
  exact flux_diff (FD_scale df (FD_of_C2 h)) (delta_diff ha (coords_chart m) h)

theorem testFlux_pair (ha : 0<a) {y : EulerShell} (m : y∈regularBox a)
    (h : C2 H (coords y)) (hs : ∀ᶠ z in 𝓝 (coords y), LeftForm (H z))
    (eq : tensorLichnerowicz a H (coords y)=0) (n : ℕ) :
    ⟪divergenceForm a H y,squaredTest (divergenceForm a H) (radialTerm a H) n y⟫=
      divergence a (testFlux a H n) (coords y) := by
  have g := radial_green ha (coords_chart m) (g:=cut2 n) (cut2_derivative n y) h hs
  rw [eq,show ∀ M, contract M 0=0 from fun _ => by simp [contract,colDot],zero_add] at g
  rw [squaredTest,divergenceForm,radialTerm,test_dot]
  exact mul_left_cancel₀ (by norm_num : (4:ℝ)≠0) g

theorem stationary_pair (ha : 0<a)
    (h : ∀ y∈regularBox a, C2 H (coords y))
    (hs : ∀ y∈regularBox a, ∀ᶠ z in 𝓝 (coords y), LeftForm (H z))
    (eq : ∀ y∈regularBox a, tensorLichnerowicz a H (coords y)=0)
    (n : ℕ) (t : BoxTrace a (boxFlux a (testFlux a H n)))
    (i : ∀ k, IntegrableOn (boxGrad a (testFlux a H n) k) (regularBox a)) :
    (∫ y, ⟪divergenceForm a H y,squaredTest (divergenceForm a H) (radialTerm a H) n y⟫
      ∂metricEndVolume a a)=0 := by
  refine Eq.trans ?_ (integral_divergence ha (V:=testFlux a H n)
    (fun y m => testFlux_diff ha m (h y m) n) t i)
  rw [box_integral ha,box_integral ha]
  apply setIntegral_congr_fun (open_box a).measurableSet
  intro y m
  exact congrArg (fun c => boxDensity y*c) (testFlux_pair ha m (h y m) (hs y m) (eq y m) n)

end Ricci5.EguchiHanson.AngularForms.FrameJet
