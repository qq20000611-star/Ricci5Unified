import Ricci5.KummerB4Christoffel

/-! # Moving the derivative of a coordinate basis across a trace -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {g h : Jet V} {b d : Sharp V}
variable {c : Change V}
variable {f k : Jet V} {r s : Sharp V} {ι : Type*} [Fintype ι]

namespace Frame

omit [FiniteDimensional ℝ V] in
theorem exchange (a : Frame V ι) (A : Bi V V) (b : Sharp V) (L : Lin V V) :
    ∑ i, A (L (a.e i)) (b (a.l i)) =
      ∑ i, A (a.e i) (b ((a.l i).comp L)) := by
  have dual (j) : (a.l j).comp L = ∑ i, a.l j (L (a.e i)) • a.l i :=
    (expand_dual a ((a.l j).comp L)).symm
  calc
    _ = ∑ i, A (∑ j, a.l j (L (a.e i)) • a.e j) (b (a.l i)) := by simp only [a.expand]
    _ = _ := by
      simp only [dual,map_sum,map_smul,sum_apply,smul_apply]
      exact Finset.sum_comm

end Frame

namespace Change

def affine (c : Change V) (x : V) : Lin V V := (c.K x).comp c.J.symm.toContinuousLinearMap

omit [FiniteDimensional ℝ V] in
theorem affine_apply (c : Change V) (x y : V) : c.affine x (c.J y) = c.K x y := by
  simp [affine]

namespace Pulls
variable (e : c.Pulls g h) (m : g.Metric b) (n : h.Metric d)
include e m n

omit [FiniteDimensional ℝ V] in
theorem derivativeInv (x : V) (l : Dual V) :
    c.J (derivInv d (h.d x) l) + c.K x (d l) =
      derivInv b (g.d (c.J x)) (c.covector l) - b ((c.covector l).comp (c.affine x)) := by
  apply m.ext
  intro w
  obtain ⟨y,rfl⟩ := c.J.surjective w
  simp only [map_add,add_apply,map_sub,sub_apply]
  rw [←e.base,derivInv_apply,derivInv_apply,map_neg,neg_apply,n.right,map_neg,neg_apply,
    m.right,m.right,e.first,e.inverse m n,m.right,ContinuousLinearMap.comp_apply,c.affine_apply]
  ring

variable (p : c.Pulls f k) (mf : f.Metric r) (nk : k.Metric s)
include p mf nk

theorem diff (x y : V) :
    c.J ((christ d h.d - christ s k.d) x y) =
      (christ b g.d - christ r f.d) (c.J x) (c.J y) := by
  simp only [sub_apply,map_sub,e.christoffel m n,p.christoffel mf nk,add_sub_add_right_eq_sub]

theorem diffD (t x y : V) :
    c.J ((dc d h t - dc s k t) x y) + c.K t ((christ d h.d - christ s k.d) x y) =
      (dc b g (c.J t) - dc r f (c.J t)) (c.J x) (c.J y) +
      (christ b g.d - christ r f.d) (c.K t x) (c.J y) +
      (christ b g.d - christ r f.d) (c.J x) (c.K t y) := by
  simp only [sub_apply,map_sub]
  rw [eq_sub_of_add_eq (e.derivative m n t x y),eq_sub_of_add_eq (p.derivative mf nk t x y)]
  abel

theorem vector (a : Frame V ι) :
    c.J (Residual.vector a k s h d) = Residual.vector a f r g b := by
  unfold Residual.vector
  rw [a.independent (c.moved a) b]
  simp only [Frame.trace,map_sum,e.diff m n p mf nk,e.inverse m n,moved]

end Pulls
end Change

end Ricci5.Kummer.Residual
