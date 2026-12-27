import Ricci5.KummerB4Change

/-! # Cancellation of third derivatives of a change of coordinates in curvature -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {g h : Jet V} {b d : Sharp V}
variable {c : Change V}

namespace Change.Pulls
variable (e : c.Pulls g h) (m : g.Metric b) (n : h.Metric d)
include e m n

theorem derivative (t x y : V) :
    c.J (dc d h t x y) + c.K t (christ d h.d x y) =
    dc b g (c.J t) (c.J x) (c.J y) + christ b g.d (c.K t x) (c.J y) +
      christ b g.d (c.J x) (c.K t y) + c.T t x y := by
  apply m.ext
  intro w
  obtain ⟨z,rfl⟩ := c.J.surjective w
  simp only [map_add,add_apply]
  rw [←e.base,n.lowerD,m.lowerD,m.lower,m.lower,e.first,e.christoffel m n]
  rw [e.second,e.second,e.second,c.sym y x,c.sym z x,c.sym z y,
    c.sym₂ t y x,c.sym₂ t z x,c.sym₂ t z y]
  simp only [map_add,add_apply,m.lower]
  simp only [m.base, m.first]
  ring

theorem curvature (x y z : V) :
    c.J (riem h d y z x) = riem g b (c.J y) (c.J z) (c.J x) := by
  simp only [riem,curve_apply,map_sub,map_add,e.christoffel m n]
  have a := e.derivative m n x y z
  have v := e.derivative m n y x z
  rw [c.sym y x,c.sym₁ y] at v
  rw [eq_sub_of_add_eq a,eq_sub_of_add_eq v]
  abel

theorem ricci {ι : Type*} [Fintype ι] (a : Frame V ι) (x y : V) :
    Residual.ricci a h d x y = Residual.ricci a g b (c.J x) (c.J y) := by
  rw [Residual.ricci,Residual.ricci,a.tr_independent (c.moved a) (riem g _ _ _)]
  unfold Frame.tr
  exact Finset.sum_congr rfl fun i _ => by
    change a.l i _ = c.covector (a.l i) (riem g b _ _ (c.J (a.e i)))
    rw [←e.curvature m n,c.covector_apply]

end Change.Pulls

end Ricci5.Kummer.Residual
