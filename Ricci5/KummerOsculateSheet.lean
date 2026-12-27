import Ricci5.KummerOsculateContact
import Ricci5.KummerMountSum

/-! # Osculating background metric and axial shear -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Osculate

open Kummer.Residual (Space q Lin Jet Form Frame Pullback Change Shift)
open ALE (Spin)
open Pencil (Sheet Stroke Positive)
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : Space X} {x : X} {h : ℝ → Stroke}
    {H : Sheet X} {u : Stroke} {f : Spin × X → W}

variable [FiniteDimensional ℝ X]
def moving (H : Sheet X) (h : ℝ → Stroke) (p : Space X) := H.product ((h p.1).value,p.2)
def coefficient (H : Sheet X) (h : ℝ → Stroke) (p : Space X) := H.lift ((h p.1).value,p.2)
def actual (H : Sheet X) (h : ℝ → Stroke) (p : Space X) :=
  -coefficient H h p (h p.1).slope
def model (H : Sheet X) (h : ℝ → Stroke) (p : Space X) :=
  -coefficient H h p ((h 0).tangent p.1)

omit [FiniteDimensional ℝ X] in
theorem correct (H : Sheet X) (h : ℝ → Stroke) (p : Space X) :
    actual H h p + coefficient H h p (rem h (q p)) = model H h p := by
  rw [actual,model,rem,map_sub,show q p = p.1 from rfl]
  abel

namespace Curve
variable (d : Curve h) (k : H.Regular (h 0).value x)
include d k

theorem base : Contact (moving H h) (H.ambient (h 0)) (0,x) :=
  d.along ((Sheet.smooth_product k).of_le (by simp))

omit [FiniteDimensional ℝ X] in
theorem generator : Contact (coefficient H h) (Pencil.along H.lift (h 0)) (0,x) :=
  d.along (k.2.of_le (by simp))

omit [FiniteDimensional ℝ X] in
theorem shift : Contact (model H h) (H.horizontal (h 0)) (0,x) := by
  let a (t : Space X) := (h 0).tangent t.1
  let m (p : Lin Spin X × Spin) := -p.1 p.2
  have w : ContDiffAt ℝ 2 a (0,x) := by unfold a Stroke.tangent; fun_prop
  have b : ContDiff ℝ 2 m := by unfold m; fun_prop
  exact ((d.generator k).pair (Contact.same w)).post (g:=m) b.contDiffAt

end Curve

end Ricci5.Osculate
