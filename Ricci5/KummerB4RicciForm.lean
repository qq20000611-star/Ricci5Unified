import Ricci5.KummerB4Lower

/-! # Bundling the Ricci contraction and a spatial Lie derivative -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

def ricciForm (a : Frame V ι) (g : Jet V) (b : Sharp V) : Form V :=
  bundle2 (ricci a g b)
    (by intros; simp only [ricci,Frame.tr,riem,curve_apply,map_add,add_apply,map_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]; ring)
    (by intros; simp only [ricci,Frame.tr,riem,curve_apply,map_smul,smul_apply,map_add,
      map_sub,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]; ring)
    (by intros; simp only [ricci,Frame.tr,riem,curve_apply,map_add,map_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]; ring)
    (by intros; simp only [ricci,Frame.tr,riem,curve_apply,map_smul,map_add,
      map_sub,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]; ring)

def lieForm (g : Jet V) (u : V) (du : Lin V V) : Form V :=
  bundle2 (lie g u du) (by unfold lie; slots) (by unfold lie; slots)
    (by unfold lie; slots) (by unfold lie; slots)

omit [FiniteDimensional ℝ V] in
theorem lie_sym {g : Jet V} (e : g.Sym) (u : V) (du : V → V) (x y : V) :
    lie g u du x y = lie g u du y x := by
  simp only [lie,e.first,e.base]; ring

end Ricci5.Kummer.Residual
