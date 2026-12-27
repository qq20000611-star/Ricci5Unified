import Ricci5.KummerB4Ricci

/-! # Metric chain rule through two spatial derivatives -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {g h : Jet V} {b d : Sharp V}

structure Change (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  J : V ≃L[ℝ] V
  K : Bi V V
  T : Tri V V
  sym : ∀ x y, K x y = K y x
  sym₁ : ∀ t x y, T t x y = T x t y
  sym₂ : ∀ t x y, T t x y = T t y x

namespace Change
variable (c : Change V)

structure Pulls (g h : Jet V) : Prop where
  base : ∀ x y, h.val x y = g.val (c.J x) (c.J y)
  first : ∀ x y z,
    h.d x y z = g.d (c.J x) (c.J y) (c.J z) +
      g.val (c.K x y) (c.J z) + g.val (c.J y) (c.K x z)
  second : ∀ t x y z, h.dd t x y z = g.dd (c.J t) (c.J x) (c.J y) (c.J z) +
    g.d (c.K t x) (c.J y) (c.J z) + g.d (c.J x) (c.K t y) (c.J z) +
    g.d (c.J x) (c.J y) (c.K t z) +
    g.d (c.J t) (c.K x y) (c.J z) + g.val (c.T t x y) (c.J z) +
    g.val (c.K x y) (c.K t z) +
    g.d (c.J t) (c.J y) (c.K x z) + g.val (c.K t y) (c.K x z) +
    g.val (c.J y) (c.T t x z)

def covector (l : Dual V) : Dual V := l.comp c.J.symm.toContinuousLinearMap
omit [FiniteDimensional ℝ V] in
theorem covector_apply (l : Dual V) (x : V) : c.covector l (c.J x) = l x := by
  simp [covector]

def moved {ι : Type*} [Fintype ι] (a : Frame V ι) : Frame V ι where
  e i := c.J (a.e i)
  l i := c.covector (a.l i)
  expand x := by
    obtain ⟨u,rfl⟩ := c.J.surjective x
    simp only [c.covector_apply,←map_smul,←map_sum,a.expand]

variable {c}
omit [FiniteDimensional ℝ V] in
theorem Pulls.inverse (e : c.Pulls g h) (m : g.Metric b) (n : h.Metric d) (l : Dual V) :
    c.J (d l) = b (c.covector l) := by
  apply m.ext
  intro w
  obtain ⟨u,rfl⟩ := c.J.surjective w
  rw [←e.base,n.right,m.right,c.covector_apply]

theorem Pulls.christoffel (e : c.Pulls g h) (m : g.Metric b) (n : h.Metric d)
    (x y : V) :
    c.J (christ d h.d x y) = christ b g.d (c.J x) (c.J y) + c.K x y := by
  apply m.ext
  intro w
  obtain ⟨z,rfl⟩ := c.J.surjective w
  rw [←e.base,n.lower,map_add,add_apply,m.lower,e.first,e.first,e.first]
  rw [c.sym y x,c.sym z x,c.sym z y,m.base (c.J x) (c.K y z),m.base (c.J y) (c.K x z)]
  ring

end Change

end Ricci5.Kummer.Residual
