import Ricci5.KummerKatoScreenTest

/-! # Strict subharmonicity of the excess of the square norm over the barrier -/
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

structure Fading (H : FrameJet.Field) (C : ℝ) : Prop where
  normal : Nonempty (NormalTensor 1 H)
  left : LeftOn 1 H
  equation : ∀ y ∈ regularBox 1, tensorLichnerowicz 1 H (coords y) = 0
  constant : 0 ≤ C
  bound : ∀ y ∈ regularBox 1, sizeSq H (coords y) ≤ C
  small : ∀ ε > 0, ∃ R : ℝ, ∀ y ∈ regularBox 1, R < y.1 → sizeSq H (coords y) ≤ ε

theorem excess_grad (m : x ∈ chart 1) (h : FD H x) (C ε : ℝ) :
    grad (excess H C ε) x = (2:ℝ) • transport H C x := by
  have p := screen_deriv C (zero_lt_one.trans m.1)
  have k : DifferentiableAt ℝ (radial (screen C)) x := radial_diff p
  have q : DifferentiableAt ℝ (sizeSq H) x := contract_diff h h
  have e := (q.hasFDerivAt.sub (k.hasFDerivAt.const_smul (2:ℝ))).sub_const ε
  funext i
  change fderiv ℝ (fun z => (sizeSq H - (2:ℝ) • radial (screen C)) z - ε) x
    (frameDirection 1 x i) = _
  rw [e.fderiv]
  change dir 1 i (sizeSq H) x - 2 * grad (radial (screen C)) x i =
    2 * (variation 1 H x i - axial (raised (screenD C)) x i)
  rw [size_rule 1 h,radial_gradient m p,mul_sub]

theorem Fading.strict (p : Fading H C) (m : y ∈ regularBox 1) :
    0 < divergence 1 (transport H C) (coords y) := by
  have v := p.normal.some.tensor.c2 m
  have h : 1 < coords y 0 := m.1
  have q := coords_chart m
  have t := screen_deriv₂ C (zero_lt_one.trans h)
  rw [transport,minus_div (variation_diff one_pos q v) (axial_diff (raised_derivative h t)),
    radial_div q t,bochner one_pos q v,sub_pos]
  refine (screen_strict p.constant h).trans_le ?_
  have r := congrArg (contract (H (coords y))) (p.equation _ m)
  rw [tensorLichnerowicz,contract_plus,curvature_gap (p.left _ m).self_of_nhds,
    show contract (H (coords y)) 0 = 0 by simp [contract,colDot]] at r
  have j := mul_le_mul_of_nonneg_left (p.bound _ m) (by positivity : 0 ≤ 16/(coords y 0)^6)
  have f := mul_nonneg (by positivity : 0 ≤ 96/(coords y 0)^6) (gap_nonneg (H (coords y)))
  unfold sizeSq at j
  linarith only [speed_nonneg 1 H (coords y),r,j,f]

end Ricci5.Kato
