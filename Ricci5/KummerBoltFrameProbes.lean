import Ricci5.KummerBoltFrameRelabel

/-! # Evaluation of a tensor and its first covariant derivative in smooth moving frames -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

open EguchiHanson.Link PeriodForm
variable {n : ℕ} {u : EulerShell} {Z : FrameJet.Field}

variable {F : Probe} {j : Fin 4}

open Kummer.Residual
variable {H : Bool → C2 → Form C2} {A : C2 → Form C2} {ξ : ALE.Spin}
  {Q : Space4 → Mat4}

def tensor (H : Bool → C2 → Form C2) : Probe :=
  fun d p L => Matrix.of fun i j => H d p (L i) (L j)

theorem tensor_smooth (f : ∀ d, ContDiff ℝ n (H d)) : Smooth n (tensor H) := by
  intro d i j
  exact (((f d).comp contDiff_fst).clm_apply ((contDiff_apply ℝ C2 i).comp contDiff_snd)).clm_apply
    ((contDiff_apply ℝ C2 j).comp contDiff_snd)

variable [FlatShape]

def differentiated (ξ : ALE.Spin) (A : C2 → Form C2) (x : Space4) :=
  grad (lc (metric ξ) (sharp ξ) x) (spatial (expr A) x)

theorem connection_smooth (k : Mark.Band ξ) :
    ContDiff ℝ 1 (lc (metric ξ) (sharp ξ)) := by
  have q : ContDiff ℝ 1 (fderiv ℝ (metric ξ)) := (metric_smooth k).fderiv_right (by simp)
  have l := (koszulL (V:=Space4)).contDiff.comp q
  apply contDiff_iff_contDiffAt.mpr
  intro x
  apply Mark.linear_smooth
  intro u
  apply Mark.linear_smooth
  intro v
  exact ((sharp_smooth k).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.clm_apply
    ((l.contDiffAt.clm_apply (contDiffAt_const (c:=u))).clm_apply (contDiffAt_const (c:=v)))

theorem differentiated_smooth (k : Mark.Band ξ) (f : ContDiff ℝ 2 A) :
    ContDiff ℝ 1 (differentiated ξ A) := by
  have l := connection_smooth k
  have q : ContDiff ℝ 1 (fderiv ℝ (expr A)) := (expr_smooth f).fderiv_right (by norm_num)
  have b : ContDiff ℝ 1 (expr A) := (expr_smooth f).of_le (by norm_num)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  apply Mark.linear_smooth
  intro u
  apply Mark.linear_smooth
  intro v
  apply Mark.linear_smooth
  intro w
  simp only [differentiated,grad_apply,spatial,Jet.d,Jet.val]
  fun_prop

end Ricci5.BoltFrame
