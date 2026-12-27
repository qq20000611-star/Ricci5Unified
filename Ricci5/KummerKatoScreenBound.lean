import Ricci5.KummerKatoScreenFlux

/-! # Qualitative decay forces the critical bound and hence the exact radial profile -/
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

theorem Fading.excess_nonpos (p : Fading H C) (h : 0 < ε) (m : y ∈ regularBox 1) :
    excess H C ε (coords y) ≤ 0 := by
  obtain ⟨R,d⟩ := p.small ε h
  apply max_test (r:=R) (normal_test p.normal.some C ε)
    (fun _ e => excess_diff (coords_chart e) (FD_of_C2 (p.normal.some.tensor.c2 e)) C ε)
    (fun _ e => transport_diff (coords_chart e) (p.normal.some.tensor.c2 e) C)
    (fun _ e => excess_grad (coords_chart e) (FD_of_C2 (p.normal.some.tensor.c2 e)) C ε) _
    (fun _ e => p.strict e) m
  intro y e r
  have n := (screen_size p.constant (show 1 < coords y 0 from e.1)).1
  unfold excess
  linarith only [d y e r,n]

theorem Fading.critical (p : Fading H C) : Static H (64*(C+1)) := by
  have c := p.constant
  refine ⟨p.normal,p.left,p.equation,by positivity,fun y h => ?_⟩
  have b := (screen_size c (show 1 < y.1 from h.1)).2
  apply le_of_forall_pos_le_add
  intro ε e
  have w := p.excess_nonpos e h
  rw [excess,show coords y 0 = y.1 from rfl] at w
  have k : 64*(C+1)/y.1^2 = 2*(32*(C+1)/y.1^2) := by ring
  rw [k]
  linarith only [w,b]

theorem Fading.classify (p : Fading H C) :
    ∃ a : ℝ, ∀ y ∈ regularBox 1, H (coords y) = (a / y.1^4) • generator 2 :=
  p.critical.classify

end Ricci5.Kato
