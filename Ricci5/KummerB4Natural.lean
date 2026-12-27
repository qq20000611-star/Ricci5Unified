import Ricci5.KummerB4Trace

/-! # Naturality of the Ricci–DeTurck operator for a pulled-back reference -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {g h : Jet V} {b d : Sharp V}
variable {c : Change V}
variable {f k : Jet V} {r s : Sharp V} {ι : Type*} [Fintype ι]
namespace Change.Pulls
variable (e : c.Pulls g h) (m : g.Metric b) (n : h.Metric d)
variable (p : c.Pulls f k) (mf : f.Metric r) (nk : k.Metric s)

include e

omit [FiniteDimensional ℝ V] in
theorem lie {w u : V} {dw du : V → V} (hw : c.J u = w)
    (hd : ∀ x, c.J (du x) + c.K x u = dw (c.J x)) (x y : V) :
    Residual.lie h u du x y = Residual.lie g w dw (c.J x) (c.J y) := by
  simp only [Residual.lie,e.first,e.base,hw,←hd,map_add,add_apply]
  rw [c.sym u x,c.sym u y]
  ring

include m n p mf nk

theorem derivative_term (t x : V) (l : Dual V) :
    c.J ((dc d h t - dc s k t) x (d l)) +
      c.J ((christ d h.d - christ s k.d) x (derivInv d (h.d t) l)) +
      c.K t ((christ d h.d - christ s k.d) x (d l)) =
    (dc b g (c.J t) - dc r f (c.J t)) (c.J x) (b (c.covector l)) +
      (christ b g.d - christ r f.d) (c.J x) (derivInv b (g.d (c.J t)) (c.covector l)) +
      (christ b g.d - christ r f.d) (c.affine t (c.J x)) (b (c.covector l)) -
      (christ b g.d - christ r f.d) (c.J x) (b ((c.covector l).comp (c.affine t))) := by
  rw [add_right_comm,e.diffD m n p mf nk,e.diff m n p mf nk,
    eq_sub_of_add_eq (e.derivativeInv m n t l),e.inverse m n,c.affine_apply]
  simp only [map_sub]
  abel

theorem vectorD (a : Frame V ι) (t : V) :
    c.J (Residual.vectorD a k s h d t) + c.K t (Residual.vector a k s h d) =
      Residual.vectorD a f r g b (c.J t) := by
  unfold Residual.vectorD Residual.vector
  rw [a.independent (c.moved a) b,a.independent (c.moved a) (derivInv b _)]
  simp only [Frame.trace,map_add,map_sum,←Finset.sum_add_distrib,
    e.derivative_term m n p mf nk]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have cancel := (c.moved a).exchange (christ b g.d - christ r f.d) b (c.affine t)
  simp only [Change.moved] at cancel ⊢
  rw [cancel]
  abel

theorem natural (a : Frame V ι) (x y : V) :
    modified a k s h d x y = modified a f r g b (c.J x) (c.J y) := by
  rw [modified,modified,e.ricci m n,
    e.lie (e.vector m n p mf nk a) (e.vectorD m n p mf nk a)]

end Change.Pulls

end Ricci5.Kummer.Residual
