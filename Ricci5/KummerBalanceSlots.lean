import Ricci5.KummerBalancePair

/-! # Two positions of an index of the lowered Levi-Civita symbol -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {g f : Jet V} {b d : Sharp V}
  (a : Frame V ι) (m : g.Metric b) (x y : V)

def first (g : Jet V) (x : V) : Form V := koszul g.d x
def last (g : Jet V) (x : V) : Form V := slot2 e u => koszul g.d e u x
def slope (g : Jet V) (x : V) : Form V := g.d.flip x

omit [FiniteDimensional ℝ V] in
theorem tensor_add (b : Sharp V) (P Q R : Form V) :
    tensor a b (P+Q) R = tensor a b P R + tensor a b Q R := by
  simp only [tensor,add_apply,Finset.sum_add_distrib]

omit [FiniteDimensional ℝ V] in
theorem tensor_add_right (b : Sharp V) (P Q R : Form V) :
    tensor a b P (Q+R) = tensor a b P Q + tensor a b P R := by
  simp only [tensor,add_apply,map_add,Finset.sum_add_distrib]

include m
theorem last_eq (e u : V) : last g x e u = g.val x (christ b g.d e u) := by
  rw [m.base,m.lower]
  rfl

theorem last_symm (e u : V) : last g x e u = last g x u e := by
  rw [last_eq m,last_eq m,m.symmetry e u]

theorem slope_eq : slope g x = first g x + last g x := by
  ext e u
  change g.d e x u = koszul g.d x e u + koszul g.d e u x
  simp only [koszul_apply,m.first]
  ring

theorem first_eq : g.d x = first g x + (first g x).flip := by
  ext e u
  change g.d x e u = koszul g.d x e u + koszul g.d x u e
  simp only [koszul_apply,m.first]
  ring

theorem exchange :
    2 * tensor a b (first g x) (first g y) +
    tensor a b (last g y) (g.d x) + tensor a b (last g x) (g.d y) =
    2 * tensor a b (slope g x) (slope g y) - 2 * tensor a b (last g x) (last g y) := by
  have h (x y : V) : tensor a b (last g x) (g.d y) =
      2 * tensor a b (first g y) (last g x) := by
    rw [tensor_symm a m,first_eq m,tensor_add,tensor_flip a m _ _ (last_symm m _),two_mul]
  rw [h,h,slope_eq m,slope_eq m,tensor_add,tensor_add_right,tensor_add_right,
    tensor_symm a m (last g x) (first g y)]
  ring

end Ricci5.Balance
