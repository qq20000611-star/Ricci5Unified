import Ricci5.KummerB4Natural

/-! # The moving-coordinate time term and exact exterior matching -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {g h : Jet V} {b d : Sharp V}
variable {c : Change V}
variable {f k : Jet V} {r s : Sharp V} {ι : Type*} [Fintype ι]

namespace Frame

omit [FiniteDimensional ℝ V] in
theorem trace_add (a : Frame V ι) (b : Sharp V) (A B : Bi V V) :
    a.trace b (A+B) = a.trace b A + a.trace b B := by
  simp only [trace,add_apply,Finset.sum_add_distrib]
end Frame

/-- The difference of background connections is contracted by the
    inverse of the regular metric, even on a collar carrying w. -/
def reference (a : Frame V ι) (k : Jet V) (s : Sharp V) (l : Jet V) (u : Sharp V)
    (d : Sharp V) := a.trace d (christ u l.d - christ s k.d)

def referenceD (a : Frame V ι) (k : Jet V) (s : Sharp V) (l : Jet V) (u : Sharp V)
    (h : Jet V) (d : Sharp V) (x : V) :=
  a.trace d (dc u l x - dc s k x) +
  a.trace (derivInv d (h.d x)) (christ u l.d - christ s k.d)

theorem switch (a : Frame V ι) (k : Jet V) (s : Sharp V) (l : Jet V) (u : Sharp V)
    (h : Jet V) (d : Sharp V) (x y : V) :
    modified a l u h d x y -
      lie h (reference a k s l u d) (referenceD a k s l u h d) x y =
    modified a k s h d x y := by
  have v : vector a l u h d + reference a k s l u d = vector a k s h d := by
    unfold vector reference
    rw [←Frame.trace_add,sub_add_sub_cancel]
  have w : vectorD a l u h d + referenceD a k s l u h d = vectorD a k s h d := by
    funext z
    rw [Pi.add_apply,vectorD,referenceD,vectorD,add_add_add_comm,
      ←Frame.trace_add,←Frame.trace_add,sub_add_sub_cancel,sub_add_sub_cancel]
  rw [modified,modified,sub_sub,←lie_add,v,w]

/-- Motion and its mixed spatial derivative, in the differentiated
    relation Φₜ = dΦ W. -/
structure Motion (c : Change V) (g : Jet V) (T U : Form V) (w : V) (dw : V → V) where
  velocity : V
  space : V → V
  transport : c.J w = velocity
  mixed : ∀ x, c.J (dw x) + c.K x w = space x
  time : ∀ x y, U x y = T (c.J x) (c.J y) + g.d velocity (c.J x) (c.J y) +
    g.val (space x) (c.J y) + g.val (c.J x) (space y)

namespace Change.Pulls
variable (e : c.Pulls g h) (m : g.Metric b) (n : h.Metric d)
variable (p : c.Pulls f k) (mf : f.Metric r) (nk : k.Metric s)
include e

omit [FiniteDimensional ℝ V] in
theorem time {T U : Form V} {w : V} {dw : V → V} (a : Motion c g T U w dw) (x y : V) :
    U x y - Residual.lie h w dw x y = T (c.J x) (c.J y) := by
  rw [a.time,Residual.lie,e.first,e.base,e.base,a.transport,←a.mixed,←a.mixed,
    c.sym w x,c.sym w y]
  simp only [map_add,add_apply]
  ring

include m n p mf nk
theorem exterior {T U : Form V} {w : V} {dw : V → V} (a : Motion c g T U w dw)
    (F : Frame V ι) (l : Jet V) (u : Sharp V) (speed : ℝ) (x y : V) :
    residual F speed l u h d U (w + speed • reference F k s l u d)
      (dw + speed • referenceD F k s l u h d) x y =
    T (c.J x) (c.J y) + speed * modified F f r g b (c.J x) (c.J y) := by
  rw [residual,lie_add,lie_scale,←e.natural m n p mf nk,←switch F k s l u,←e.time a]
  ring
end Change.Pulls

end Ricci5.Kummer.Residual
