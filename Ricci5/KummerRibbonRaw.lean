import Ricci5.KummerRibbonWalk
import Ricci5.KummerRibbonMaterial
import Ricci5.KummerRibbonRicci

/-! # The unsplit metric and its Ricci contribution -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ribbon

open Kummer.Residual
open ALE (Spin)
open Pencil
variable {X W E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : X} {p : Spin × X} {u : Stroke} {b : Spin} {H : Sheet X} {K : Sheet W}
    {ψ : Spin × X → W} {f : Spin × X → E}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ W]

def raw (H : Sheet X) (u : Stroke) := Mount.coat (H.horizontal u) (H.ambient u)
def inverse (H : Sheet X) (u : Stroke) (x : X) :=
  (H.shear u x).sharp (H.input u x).ref

theorem raw_smooth (m : H.Regular u.value x) : ContDiffAt ℝ 2 (raw H u) (0,x) :=
  Mount.smooth ((Sheet.regular_horizontal m).of_le (by simp))
    ((smooth (Sheet.smooth_product m)).of_le (by simp))

theorem raw_jet (m : H.Regular u.value x) :
    spatial (raw H u) (0,x) = (H.shear u x).coord (H.back u x) :=
  Mount.spatial_coat ((Sheet.regular_horizontal m).of_le (by simp))
    ((smooth (Sheet.smooth_product m)).of_le (by simp))

theorem good (m : H.Sound u.value x) : (H.input u x).Valid 0 :=
  m.valid ⟨by intros; rfl,by intros; rfl,by intros; rfl,by intros; rfl⟩
    (by rw [add_zero]; exact m.positive_base)

theorem raw_metric (m : H.Sound u.value x) :
    (spatial (raw H u) (0,x)).Metric (inverse H u x) := by
  rw [raw_jet m.regular]
  exact (H.shear u x).coord_metric (good m).shear (good m).metric

theorem free_eq (m : H.Sound u.value x) (a : Frame (Space X) ι) (y z : Space X) :
    (H.input u x).free a y z =
    material H u x y z + 2 * ricci a (spatial (raw H u) (0,x)) (inverse H u x)
      ((H.shear u x).J y) ((H.shear u x).J z) := by
  have k := Mount.equation (good m) a y z
  have l : (H.input u x).free a y z = (H.input u x).flow a 0 y z := by
    rw [Input.flow_eq,add_zero,Input.inv,add_zero]
    rfl
  rw [l,k,add_zero,Shift.rate_lie,raw_jet m.regular]
  change Shift.evolution _ _ (H.twist u x) _ _ _ _ +
    modified a _ _ _ ((H.shear u x).sharp ((H.input u x).base+0).val.inverse) _ _ = _
  rw [add_zero,material_eq m.regular,Input.ref,modified_self]
  rfl

end Ricci5.Ribbon
