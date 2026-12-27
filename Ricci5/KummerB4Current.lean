import Ricci5.KummerB4Distribution
import Ricci5.KummerB4Ricci

/-! # Coordinate fluxes in the weak Ricci–DeTurck equation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


/-- Only first derivatives occur in the undifferentiated coordinate data. -/
abbrev Value (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Form V × Tri V ℝ × Bi V V × V × ℝ

structure Rate (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  dt : Form V
  dc : Tri V V
  dw : V → V

abbrev Term (ι : Type*) := Option (Option (Option ι))
variable (a : Frame V ι) (x y : V)

def direction : Term ι → ℝ × V
  | none => (1,0)
  | some none => (0,x)
  | some (some none) => (0,y)
  | some (some (some i)) => (0,a.e i)

namespace Value
variable (r : Value V)
def metric := r.1
def grad := r.2.1
def conn := r.2.2.1
def drift := r.2.2.2.1
def lapse := r.2.2.2.2
def flux : Term ι → ℝ
  | none => r.metric x y
  | some none => -(2*r.lapse) * (∑ i, a.l i (r.conn (a.e i) y)) - r.metric r.drift y
  | some (some none) => -r.metric x r.drift
  | some (some (some i)) => 2*r.lapse * a.l i (r.conn x y)

def lower :=
  2*r.lapse * (∑ i, a.l i
    (r.conn (a.e i) (r.conn x y) - r.conn x (r.conn (a.e i) y))) +
  r.grad x r.drift y + r.grad y x r.drift - r.grad r.drift x y

variable (d : Rate V)
def derivative : Term ι → ℝ
  | none => d.dt x y
  | some none => -(2*r.lapse) * (∑ i, a.l i (d.dc x (a.e i) y)) -
    (r.grad x r.drift y + r.metric (d.dw x) y)
  | some (some none) => -(r.grad y x r.drift + r.metric x (d.dw y))
  | some (some (some i)) => 2*r.lapse * a.l i (d.dc (a.e i) x y)

def classical :=
  d.dt x y + 2*r.lapse * a.tr (curve r.conn d.dc x y) -
  (r.grad r.drift x y + r.metric (d.dw x) y + r.metric x (d.dw y))

theorem divergence : r.classical a x y d - r.lower a x y =
    ∑ i, r.derivative a x y d i := by
  simp only [Fintype.sum_option,derivative,lower,classical,Frame.tr,curve_apply,
    map_add,map_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring
end Value
end Weak

end Ricci5.Kummer.Residual
