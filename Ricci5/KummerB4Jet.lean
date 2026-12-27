import Ricci5.KummerB4Bundle

/-! # First and second spatial slots of a metric -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

abbrev Jet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Form V × Tri V ℝ × Quad V ℝ

namespace Jet

def val (g : Jet V) : Form V := g.1
def d (g : Jet V) : Tri V ℝ := g.2.1
def dd (g : Jet V) : Quad V ℝ := g.2.2
def const (g : Form V) : Jet V := (g,0,0)

structure Sym (g : Jet V) : Prop where
  base : ∀ x y, g.val x y = g.val y x
  first : ∀ i x y, g.d i x y = g.d i y x
  second : ∀ i j x y, g.dd i j x y = g.dd i j y x
  commute : ∀ i j, g.dd i j = g.dd j i

structure Metric (g : Jet V) (b : Sharp V) : Prop extends Sym g where
  positive : ∀ x, x ≠ 0 → 0 < g.val x x
  right : ∀ f, g.val (b f) = f
  left : ∀ x, b (g.val x) = x

variable {g h : Jet V} {b : Sharp V}
omit [FiniteDimensional ℝ V] in
theorem Metric.dual (m : g.Metric b) (f l : Dual V) : f (b l) = l (b f) := by
  have eq := m.base (b f) (b l)
  rwa [m.right,m.right] at eq

omit [FiniteDimensional ℝ V] in
theorem Metric.ext (m : g.Metric b) {u v : V}
    (a : ∀ z, g.val u z = g.val v z) : u = v := by
  calc u = b (g.val u) := (m.left u).symm
       _ = b (g.val v) := congrArg b (ContinuousLinearMap.ext a)
       _ = v := m.left _

omit [FiniteDimensional ℝ V] in
theorem Sym.add (a : g.Sym) (b : h.Sym) : (g+h).Sym := by
  constructor
  · intro x y; exact congrArg₂ (·+·) (a.base x y) (b.base x y)
  · intro i x y; exact congrArg₂ (·+·) (a.first i x y) (b.first i x y)
  · intro i j x y; exact congrArg₂ (·+·) (a.second i j x y) (b.second i j x y)
  · intro i j; exact congrArg₂ (·+·) (a.commute i j) (b.commute i j)

end Jet

def koszul (A : Tri V ℝ) : Bi V (Dual V) :=
  slot3 x y z => (A x y z + A y x z - A z x y) / 2

theorem koszul_apply (A : Tri V ℝ) (x y z : V) :
    koszul A x y z = (A x y z + A y x z - A z x y) / 2 := rfl

def koszulL : Lin (Tri V ℝ) (Bi V (Dual V)) :=
  bundle koszul
    (by intro A B; ext x y z; simp only [koszul_apply,add_apply]; ring)
    (by intro k A; ext x y z; simp only [koszul_apply,smul_apply,smul_eq_mul]; ring)

def christ (b : Sharp V) (A : Tri V ℝ) : Bi V V := slot2 x y => b (koszul A x y)

def dc (b : Sharp V) (g : Jet V) : Tri V V :=
  slot3 t x y =>
    b (koszulL (g.dd t) x y - g.d t (christ b g.d x y))

theorem christ_apply (b : Sharp V) (A : Tri V ℝ) (x y : V) :
    christ b A x y = b (koszul A x y) := rfl

theorem dc_apply (b : Sharp V) (g : Jet V) (t x y : V) :
    dc b g t x y = b (koszulL (g.dd t) x y - g.d t (christ b g.d x y)) := rfl

variable {g : Jet V} {b : Sharp V}
namespace Jet.Metric

theorem lower (m : g.Metric b) (x y z : V) :
    g.val (christ b g.d x y) z = (g.d x y z + g.d y x z - g.d z x y) / 2 := by
  rw [christ_apply,m.right,koszul_apply]

theorem lowerD (m : g.Metric b) (t x y z : V) :
    g.val (dc b g t x y) z =
      (g.dd t x y z + g.dd t y x z - g.dd t z x y) / 2 - g.d t (christ b g.d x y) z := by
  rw [dc_apply,m.right,sub_apply]; rfl

theorem symmetry (m : g.Metric b) (x y : V) : christ b g.d x y = christ b g.d y x := by
  apply m.ext
  intro z
  rw [m.lower,m.lower,m.first z x y]
  ring

theorem symmetryD (m : g.Metric b) (t x y : V) : dc b g t x y = dc b g t y x := by
  apply m.ext
  intro z
  rw [m.lowerD,m.lowerD,m.second t z x y,m.symmetry x y]
  ring

theorem compatible (m : g.Metric b) (x y z : V) :
    g.d x y z = g.val (christ b g.d x y) z + g.val (christ b g.d x z) y := by
  rw [m.lower,m.lower,m.first x y z]
  ring

end Jet.Metric

end Ricci5.Kummer.Residual
