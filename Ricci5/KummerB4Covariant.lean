import Ricci5.KummerB4Ricci

/-! # The covariant gradient and Hessian of a symmetric perturbation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def grad (C : Bi V V) (h : Jet V) : Tri V ℝ :=
  slot3 x y z => h.d x y z - h.val (C x y) z - h.val y (C x z)

def gradD (C : Bi V V) (D : Tri V V) (h : Jet V) : Quad V ℝ :=
  slot4 t x y z => h.dd t x y z - h.d t (C x y) z - h.val (D t x y) z -
    h.d t y (C x z) - h.val y (D t x z)

def action (C : Bi V V) (A : Tri V ℝ) : Quad V ℝ :=
  slot4 t x y z => A (C t x) y z + A x (C t y) z + A x y (C t z)

def hess (C : Bi V V) (D : Tri V V) (h : Jet V) : Quad V ℝ :=
  gradD C D h - action C (grad C h)

variable (C : Bi V V) (D : Tri V V) (h : Jet V)

theorem grad_apply (x y z : V) :
    grad C h x y z = h.d x y z - h.val (C x y) z - h.val y (C x z) := rfl

theorem gradD_apply (t x y z : V) :
    gradD C D h t x y z = h.dd t x y z - h.d t (C x y) z - h.val (D t x y) z -
    h.d t y (C x z) - h.val y (D t x z) := rfl

theorem hess_apply (t x y z : V) :
    hess C D h t x y z = gradD C D h t x y z -
      (grad C h (C t x) y z + grad C h x (C t y) z + grad C h x y (C t z)) := rfl

variable {h}
theorem Jet.Sym.grad_sym (s : h.Sym) (x y z : V) :
    grad C h x y z = grad C h x z y := by
  simp only [grad_apply,s.first,s.base]; ring

theorem Jet.Sym.hess_sym (s : h.Sym) (t x y z : V) :
    hess C D h t x y z = hess C D h t x z y := by
  simp only [hess_apply,gradD_apply,s.grad_sym,s.second,s.first,s.base]; ring

theorem Jet.Sym.ricci_identity (s : h.Sym) (c : ∀ x y, C x y = C y x) (t x y z : V) :
    hess C D h t x y z - hess C D h x t y z =
      -h.val (curve C D x y t) z - h.val y (curve C D x z t) := by
  simp only [hess_apply,gradD_apply,grad_apply,curve_apply,map_add,map_sub,sub_apply,
    add_apply,c t x,s.commute t x]
  ring

end Ricci5.Kummer.Residual
