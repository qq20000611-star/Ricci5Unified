import Ricci5.KummerBoltFrameForms

/-! # Smooth positive background and its canonical inverse on both full affine domains -/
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

variable [FlatShape]

def metric (ξ : ALE.Spin) := expr (Mark.affine ξ)
def sharp (ξ : ALE.Spin) (x : Space4) := (metric ξ x).inverse

variable (k : Mark.Band ξ)
include k

theorem metric_smooth : ContDiff ℝ ∞ (metric ξ) :=
  expr_smooth (contDiff_iff_contDiffAt.mpr fun p =>
    Mark.affine_smooth (p₀:=p) (f:=fun _ => ξ) (A:=id) k contDiffAt_const contDiffAt_id)

theorem metric_positive (x y : Space4) (h : y ≠ 0) : 0 < metric ξ x y y :=
  k.affine_positive _ _ ((map_ne_zero_iff encode.symm encode.symm.injective).mpr h)

theorem metric_regular (x : Space4) : Regular (metric ξ) (sharp ξ) x where
  smooth := (metric_smooth k).contDiffAt.of_le (by simp)
  dual := Eventually.of_forall fun z => inverse (metric_positive k z)
  sym := Eventually.of_forall fun _ _ _ => Mark.affine_symm ξ _ _ _
  pos := metric_positive k x

theorem sharp_smooth : ContDiff ℝ ∞ (sharp ξ) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    ((metric_regular k x).dual.self_of_nhds.smooth ∞).comp x (metric_smooth k).contDiffAt

end Ricci5.BoltFrame
