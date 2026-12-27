import Ricci5.KummerCapTestNormal

/-! # Full adjoint formula for tensor tests with compact radial support -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.CapTest

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

theorem vanishing (h : ∀ z : Space4, r < z 0 → P z = 0) (m : r < x 0) :
    current a P H x = 0 := by
  have e (i j : Fin 4) : (fun z => P z i j) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(continuous_apply (0:Fin 4)).continuousAt.eventually (lt_mem_nhds m)] with z b
    rw [h z b]
    rfl
  have k (i : Fin 4) : frameNabla a P i x = 0 := by
    ext j l
    simp only [frameNabla,Matrix.of_apply,Matrix.sub_apply,(e _ _).fderiv_eq,
      fderiv_const_apply,h x m,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply,
      _root_.zero_apply,add_zero,sub_zero]
  funext i
  simp [current,cross,h x m,k,contract,colDot]

theorem green (ha : 0 < a) (h : NormalTensor a H) (p : NormalTensor a P)
    (q : ∀ z : Space4, r < z 0 → P z = 0) :
    Integrable (fun y => contract (P (coords y)) (tensorLichnerowicz a H (coords y)) -
       contract (H (coords y)) (tensorLichnerowicz a P (coords y))) (metricEndVolume a a) ∧
    (∫ y, contract (P (coords y)) (tensorLichnerowicz a H (coords y)) -
       contract (H (coords y)) (tensorLichnerowicz a P (coords y)) ∂metricEndVolume a a) = 0 := by
  have c : NormalFlux a (current a P H) := by
    have v : flow a (fun _ => 1) P H = current a P H :=
      funext fun _ => one_smul ℝ _
    exact v ▸ normal p h (u:=fun _ => 1) contDiff_const
  have t := (compact ha c (fun y m =>
    current_diff ha (coords_chart m) (p.tensor.c2 m) (h.tensor.c2 m)) (r:=r)
      (fun _ k => vanishing q k))
  suffices e : total a (current a P H) =ᵐ[metricEndVolume a a] fun y =>
      contract (P (coords y)) (tensorLichnerowicz a H (coords y)) -
       contract (H (coords y)) (tensorLichnerowicz a P (coords y)) from
    ⟨t.1.congr e,(integral_congr_ae e).symm.trans t.2⟩
  filter_upwards [ae_box ha] with y m
  exact (div_current ha (coords_chart m) (p.tensor.c2 m) (h.tensor.c2 m))

end Ricci5.CapTest
