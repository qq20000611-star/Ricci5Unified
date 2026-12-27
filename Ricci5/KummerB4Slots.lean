import Ricci5.KummerB4Change

/-! # Two-jet action of a moving frame on a covariant two-tensor -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

abbrev LinearJet (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Lin V V × Bi V V × Tri V V

namespace Jet
def along (g : Jet V) (J : Lin V V) (K : Bi V V) : Jet V :=
  (g.val,g.d.comp J,slot2 t x => g.dd (J t) (J x) + g.d (K t x))

theorem along_val (g : Jet V) (J : Lin V V) (K : Bi V V) : (g.along J K).val = g.val := rfl
theorem along_d (g : Jet V) (J : Lin V V) (K : Bi V V) (x : V) :
    (g.along J K).d x = g.d (J x) := rfl
theorem along_dd (g : Jet V) (J : Lin V V) (K : Bi V V) (t x : V) :
    (g.along J K).dd t x = g.dd (J t) (J x) + g.d (K t x) := rfl
end Jet

namespace LinearJet

def A (l : LinearJet V) := l.1
def B (l : LinearJet V) := l.2.1
def C (l : LinearJet V) := l.2.2

variable (l : LinearJet V) (g : Jet V)

def value : Form V :=
  slot2 y z => g.val (l.A y) (l.A z)

def first : Tri V ℝ :=
  slot3 x y z => g.d x (l.A y) (l.A z) + g.val (l.B x y) (l.A z) + g.val (l.A y) (l.B x z)

def second : Quad V ℝ :=
  slot4 t x y z =>
    g.dd t x (l.A y) (l.A z) +
    g.d x (l.B t y) (l.A z) + g.d x (l.A y) (l.B t z) +
    g.d t (l.B x y) (l.A z) + g.val (l.C t x y) (l.A z) + g.val (l.B x y) (l.B t z) +
    g.d t (l.A y) (l.B x z) + g.val (l.B t y) (l.B x z) + g.val (l.A y) (l.C t x z)

def act : Jet V := (l.value g,l.first g,l.second g)

theorem act_val (x y : V) : (l.act g).val x y = g.val (l.A x) (l.A y) := rfl
theorem act_d (x y z : V) : (l.act g).d x y z =
    g.d x (l.A y) (l.A z) + g.val (l.B x y) (l.A z) + g.val (l.A y) (l.B x z) := rfl
theorem act_dd (t x y z : V) : (l.act g).dd t x y z =
    g.dd t x (l.A y) (l.A z) +
    g.d x (l.B t y) (l.A z) + g.d x (l.A y) (l.B t z) +
    g.d t (l.B x y) (l.A z) + g.val (l.C t x y) (l.A z) + g.val (l.B x y) (l.B t z) +
    g.d t (l.A y) (l.B x z) + g.val (l.B t y) (l.B x z) +
    g.val (l.A y) (l.C t x z) := rfl

end LinearJet

end Ricci5.Kummer.Residual
