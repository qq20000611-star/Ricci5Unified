import Ricci5.KummerShelterSound
import Ricci5.KummerCanvasPlate
import Ricci5.KummerMarkPositive

/-! # Constant backgrounds with zero connection have identically zero baseline -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

theorem constant {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {ι : Type} [Fintype ι] (a : Frame X ι) (F : Form X) (s : Sharp X)
    (p y z : X) : ricci a (spatial (fun _ => F) p) s y z = 0 := by
  have b (i j : X) : koszul 0 i j = 0 := by
    apply ContinuousLinearMap.ext; intro k; simp [koszul_apply]
  simp [ricci,Frame.tr,riem,curve_apply,christ_apply,dc_apply,spatial,Jet.d,Jet.dd,b]

variable [FlatShape]

def plain : Sheet C2 := ⟨fun _ => euclid,fun _ => 0⟩

theorem plain_sound (v : Spin) (q : C2) : plain.Sound v q :=
  ⟨⟨contDiffAt_const,contDiffAt_const⟩,flat_positive,Eventually.of_forall fun _ => euclid_symm⟩

theorem flat (u : Stroke) (q : C2) (y z : Canvas.Room) :
    (plain.input u q).free Canvas.frame y z = 0 := by
  have a : Ribbon.raw plain u = fun _ => Ribbon.raw plain u (0,q) := by
    funext p
    apply ContinuousLinearMap.ext; intro i
    apply ContinuousLinearMap.ext; intro j
    simp [Ribbon.raw,Mount.coat_apply,Sheet.horizontal,Sheet.ambient,along,Sheet.product,plain]
  rw [Ribbon.free_eq (plain_sound _ _),a,constant,mul_zero,add_zero]
  simp [Ribbon.material,Ribbon.vector,Ribbon.curl,plain]

end Ricci5.Shelter
