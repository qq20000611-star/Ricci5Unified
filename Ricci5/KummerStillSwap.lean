import Ricci5.KummerStillRigid
import Ricci5.KummerStillRadial
import Ricci5.KummerCollarSwap

/-! # Compatibility of the two affine phase lifts with chart interchange -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Still

open Kummer Kummer.Residual Kummer.PeriodFrame Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open ALE (Spin)
open EguchiHanson EguchiHanson.AngularForms
open Pencil
variable [FlatShape] {u : Stroke} {x : Space4} {ξ : Spin}
    {p : C2} {d : Bool}

open Meridian

theorem swap (e : p.1 ≠ 0) (ξ : Spin) :
    Ribbon.Covers (patch true) (patch false) (fun z => affineChange z.2) (ξ,p) := by
  have k : ∀ᶠ q : Spin × C2 in 𝓝 (ξ,p), q.2.1 ≠ 0 :=
    continuousAt_snd.fst.eventually_ne e
  refine rigid (f:=affineChange)
    (((affineChange_analytic e).restrict_scalars ℝ).of_le (by norm_num)) ?_ ?_
  · filter_upwards [k] with q j
    intro i l
    rw [((affineChange_analytic j).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
    exact (Mark.switch_affine _ j _ _).symm
  filter_upwards [k] with q j
  intro w
  rw [((affineChange_analytic j).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  exact (Collar.switch j true _ w).symm

end Ricci5.Still
