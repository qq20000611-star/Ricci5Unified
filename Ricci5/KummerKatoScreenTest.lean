import Ricci5.KummerKatoLocalStokes

/-! # A smooth positive-set test for strictly subharmonic functions -/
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

open Real (smoothTransition)

theorem rise : ContDiff ℝ 1 smoothTransition := Real.smoothTransition.contDiff (n:=1)

theorem rise_test (d : DifferentiableAt ℝ f x) (q : VD U x)
    (e : grad f x = (2:ℝ) • U x) :
    smoothTransition (f x) * divergence 1 U x ≤
      divergence 1 (times (smoothTransition ∘ f) U) x := by
  have t := (rise.differentiable one_ne_zero (f x)).hasDerivAt
  rw [times_div (t.differentiableAt.comp x d) q,Function.comp_apply]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  have j : dir 1 i f x = 2 * U x i := congrFun e i
  rw [grad,dir_comp t d,j]
  have a : 0 ≤ deriv smoothTransition (f x) := Real.smoothTransition.monotone.deriv_nonneg
  exact (mul_nonneg (mul_nonneg a (by norm_num : (0:ℝ)≤2)) (sq_nonneg (U x i))).trans_eq (by ring)

theorem max_test (b : NormalFlux 1 (times (smoothTransition ∘ f) U))
    (d : ∀ y ∈ regularBox 1, DifferentiableAt ℝ f (coords y))
    (v : ∀ y ∈ regularBox 1, VD U (coords y))
    (e : ∀ y ∈ regularBox 1, grad f (coords y) = (2:ℝ) • U (coords y))
    (h : ∀ y ∈ regularBox 1, r < y.1 → f (coords y) ≤ 0)
    (k : ∀ y ∈ regularBox 1, 0 < divergence 1 U (coords y)) (m : y ∈ regularBox 1) :
    f (coords y) ≤ 0 := by
  apply strict_test (r:=r) b (fun y u => times_diff
    ((rise.differentiable one_ne_zero _).comp _ (d y u)) (v y u)) _ _ _ (fun y u => (d y u).continuousAt) m
  · intro y u a
    rw [times,Function.comp_apply,Real.smoothTransition.zero_of_nonpos (h y u a),zero_smul]
  · exact fun y u => (mul_nonneg (Real.smoothTransition.nonneg _) (k y u).le).trans
      (rise_test (d y u) (v y u) (e y u))
  exact fun y u a => (mul_pos (Real.smoothTransition.pos_of_pos a) (k y u)).trans_le
    (rise_test (d y u) (v y u) (e y u))

def excess (H : FrameJet.Field) (C ε : ℝ) (x : Space4) :=
  sizeSq H x - 2 * screen C (x 0) - ε
def transport (H : FrameJet.Field) (C : ℝ) := variation 1 H - axial (raised (screenD C))

theorem excess_diff (m : x ∈ chart 1) (h : FD H x) (C ε : ℝ) :
    DifferentiableAt ℝ (excess H C ε) x :=
  ((contract_diff h h).sub ((radial_diff
    (screen_deriv C (zero_lt_one.trans m.1))).const_mul 2)).sub_const ε

theorem transport_diff (m : x ∈ chart 1) (h : C2 H x) (C : ℝ) : VD (transport H C) x :=
  fun i => (variation_diff one_pos m h i).sub (axial_diff
    (raised_derivative m.1 (screen_deriv₂ C (zero_lt_one.trans m.1))) i)

end Ricci5.Kato
