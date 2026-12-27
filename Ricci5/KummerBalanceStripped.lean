import Ricci5.KummerB4Slots

/-! # The derivative of a first metric slot in a parameter-dependent frame -/
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {g f : Jet V} {b d : Sharp V}
  (a : Frame V ι) (m : g.Metric b) (x y : V)

namespace Stripped
variable (g : Jet V) (L N : LinearJet V)

def gradient := (N.act g).d

def second : Quad V ℝ :=
  slot4 t x y z =>
    g.dd t x (L.A y) (L.A z) +
    g.d x (L.B t y) (L.A z) + g.d x (L.A y) (L.B t z) +
    g.d t (N.B x y) (L.A z) + g.val (N.C t x y) (L.A z) + g.val (N.B x y) (L.B t z) +
    g.d t (L.A y) (N.B x z) + g.val (L.B t y) (N.B x z) + g.val (L.A y) (N.C t x z)

theorem second_apply (t x y z : V) :
    second g L N t x y z =
    g.dd t x (L.A y) (L.A z) +
    g.d x (L.B t y) (L.A z) + g.d x (L.A y) (L.B t z) +
    g.d t (N.B x y) (L.A z) + g.val (N.C t x y) (L.A z) + g.val (N.B x y) (L.B t z) +
    g.d t (L.A y) (N.B x z) + g.val (L.B t y) (N.B x z) + g.val (L.A y) (N.C t x z) := rfl

end Stripped

end Ricci5.Balance
