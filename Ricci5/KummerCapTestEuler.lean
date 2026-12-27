import Ricci5.KummerCapTestMeasure

/-! # Euler pullback of a general fixed-coordinate covariant field -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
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

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

open Kummer.Residual
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I}

def transform (a : ℝ) (Q : Space4 → Mat4) (x : Space4) :=
  form (inBasis (eulerJac a x) (Q (fromEuler a x)))

variable (ha : 0 < a) (hx : x ∈ chart a)
include ha hx

theorem coordinates (Q : Space4 → Mat4) :
    Spatial.project a (transform a Q) x = frame a Q x := by
  have p := ALE.from_mem ha hx
  have w : transform a Q x = Spatial.realize a (frame a Q) x := by
    rw [transform,Spatial.realize,frame,Function.comp_apply,← ALE.coframe_change ha hx,
      ←composite,recover (sq_pos_of_pos ha) p]
  refine Eq.trans ?_ (Spatial.project_realize ha hx _)
  funext i j
  rw [Spatial.project_apply,Spatial.project_apply,w]

theorem pull (Q : Space4 → Mat4) :
    Pullback (fromEuler a) (form ∘ Q) (transform a Q) x := by
  filter_upwards [(isOpen_chart a).eventually_mem hx] with y m v w
  exact Spatial.pull_matrix ha m _ v w

theorem smooth (d : ContDiffAt ℝ 2 (form ∘ Q) (fromEuler a x)) :
    ContDiffAt ℝ 2 (transform a Q) x := by
  have b := (Spatial.from_smooth ha hx).of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)
  have l : ContDiffAt ℝ 2 (fderiv ℝ (fromEuler a)) x :=
    b.fderiv_right (by norm_num)
  apply Mark.linear_smooth
  intro v
  apply Mark.linear_smooth
  intro w
  exact (((d.comp x (b.of_le (by norm_num))).clm_apply
    (l.clm_apply (contDiffAt_const (c:=v)))).clm_apply
      (l.clm_apply (contDiffAt_const (c:=w)))).congr_of_eventuallyEq
        ((pull ha hx Q).mono fun _ e => e v w)

theorem pulls (d : ContDiffAt ℝ 2 (form ∘ Q) (fromEuler a x)) :
    (Spatial.relabel ha hx).Pulls (spatial (form ∘ Q) (fromEuler a x)) (spatial (transform a Q) x) :=
  (pull ha hx Q).spatial _ d (smooth ha hx d) _ rfl

end Ricci5.CapTest
