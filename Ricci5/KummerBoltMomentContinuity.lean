import Ricci5.KummerBoltMomentSign
import Ricci5.KummerCapReadClassical

/-! # Continuity of the physical tensor pairing throughout the open chart -/
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltMoment

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open BoltColumns (point atBox)
open BoltProfile (raw pos e)
open Kummer.Residual
open MeasureTheory
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {a r u t g S T : ℝ} {w : OpenChart} {y : EulerShell} {x v : Space4}
    {i j : Fin 4} {m : Fin 3} {p : C2} {b : Tip} {d : Bool} {ξ : ALE.Spin}
    {H : Bool → C2 → Form C2} {Q : Space4 → Mat4}

variable [FlatShape] {U : ProductAtlas.Tensor}

def direction (a : ℝ) (w : OpenChart) (i : Fin 4) : C2 :=
  (a⁻¹ • (e w i).1,a • (e w i).2)

theorem direction_cont (a : ℝ) (i : Fin 4) : Continuous (fun w => direction a w i) :=
  ((continuous_const (y:=a⁻¹)).smul (BoltProfile.e_cont i).fst).prodMk
    ((continuous_const (y:=a)).smul (BoltProfile.e_cont i).snd)

theorem cont (h : 0 < a) (l : BoltFrame.Classical H) :
    Continuous (model a H) := by
  have f := (l.regular false).continuous.comp
    ((CapScale.dilate_continuous a).comp BoltProfile.pos_cont)
  refine continuous_matrix fun i j => ?_
  have p := (f.clm_apply (direction_cont a i)).clm_apply (direction_cont a j)
  refine p.congr (fun w => ?_)
  rw [affine h l.overlap,loc_zero,from_loc,vscale h,vscale h]
  rfl

theorem probe_cont (h : 0 < a) (l : BoltFrame.Classical H) (g : ℝ) :
    Continuous (probe a g H) := by
  have c : Continuous (fun w => BoltColumns.point w 3) := (continuous_apply 3).comp BoltColumns.cont
  have k := BoltColumns.pack_cont.comp (c.prodMk (cont h l))
  exact ((continuous_const (y:=g)).mul ((ExactCut.mask_smooth (VolumeRead.opening (a^2))).continuous.comp (radius_cont h))).smul k

theorem null (h : 0 < a) (l : Mark.Band ξ) (d : a^2 = PeriodFrame.magnitude ξ)
    (b : BoltFrame.Classical H) (e : Recenter.pick ξ (BoltFrame.material H) = 0) (g : ℝ)
    (m : Fin 3) : (∫ w, integrand a g H m w ∂chartVol one_pos) = 0 := by
  rw [integral h m (probe_cont h b g),mass_zero h l.1 d e,mul_zero,mul_zero]

end Ricci5.BoltMoment
