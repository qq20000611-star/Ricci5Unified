import Ricci5.KummerBoltMomentScale

/-! # The rescaled affine frame has the physical orthonormal vectors -/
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

open BoltFrame (vector horizontal fibre)

theorem hscale (a r : ℝ) (x v : Space4) (d : Bool) :
    horizontal d (a*r) (stretch a x) v = a⁻¹ • horizontal d r x v := by
  unfold horizontal
  rw [scaled,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv]
  change _ * _ * phase (-(x 3+BoltFrame.angle d x)) * _ / _ = _
  simp only [CapScale.dilate]
  ring

theorem fscale (a r : ℝ) (x v : Space4) (d : Bool) :
    fibre d (a*r) (stretch a x) v = a • fibre d r x v := by
  unfold BoltFrame.fibre
  rw [Complex.real_smul,Complex.ofReal_mul]
  change _ * _ * phase (x 3+BoltFrame.angle d x) * _ = _
  ring

theorem vscale (h : 0 < a) (r : ℝ) (x v : Space4) (d : Bool) :
    vector d (a*r) (stretch a x) v =
      (a⁻¹ • (vector d r x v).1, a • (vector d r x v).2) := by
  simp only [BoltFrame.vector,hscale,fscale,scaled,CapScale.dilate,CapMetric.coefficient,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_pow]
  congr 1
  rw [←mul_div_assoc]
  congr 1
  have k : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp

theorem embed (h : 0 < a) (w : OpenChart) (i : Fin 4) :
    CapRead.embed (vector false (loc a w 0) (ALE.fromEuler a (loc a w)) (Spatial.unit i)) =
      CapLens.frame a (CapRead.embed (e w i)) := by
  rw [loc_zero,from_loc,vscale h,CapRead.embed_eq,CapRead.embed_eq,CapLens.apply_frame]
  rfl

end Ricci5.BoltMoment
