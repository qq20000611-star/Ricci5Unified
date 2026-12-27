import Ricci5.KummerB4Lichnerowicz
import Ricci5.KummerB4Reframe

/-! # Linearity of the Lichnerowicz action -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable (C : Bi V V) (D : Tri V V) (h l : Jet V)
theorem grad_add : grad C (h+l) = grad C h + grad C l := by
  ext; simp only [grad_apply,Jet.add_d,Jet.add_val,add_apply]; ring

theorem hess_add : hess C D (h+l) = hess C D h + hess C D l := by
  ext
  simp only [hess_apply,gradD_apply,grad_add,Jet.add_val,Jet.add_d,Jet.add_dd,add_apply]
  ring

theorem riem_add (g : Jet V) (b : Sharp V) (x y z t : V) :
    riem g b x (y+z) t = riem g b x y t + riem g b x z t := by
  simp only [riem,curve_apply,map_add]
  abel

theorem lich_add (a : Frame V ι) (g : Jet V) (b : Sharp V) (x y : V) :
    lich a g b (h+l) x y = lich a g b h x y + lich a g b l x y := by
  simp only [lich,rough,hess_add,Jet.add_val,add_apply,rmAct,ricci,Frame.tr,
    map_add,riem_add,Finset.sum_add_distrib]
  ring

end Ricci5.Kummer.Residual
