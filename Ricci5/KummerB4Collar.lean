import Ricci5.KummerB4GaugeChange
import Ricci5.KummerB4SmoothBaseline
import Ricci5.KummerB4Compare
import Ricci5.KummerB4BaseBound

/-! # A local collar with its regular comparator and retained axis gauge -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

structure Collar (I X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  family : SliceData I X
  l : I → ℝ
  η : Points I → Form X
  r : Points I → Sharp X
  kt : Points I → ℝ
  u : Points I → ℝ
  du : Points I → ℝ
  rest : Points I → Gauge X

namespace Collar
variable {z : Collar I X}
open SliceData
variable (z : Collar I X)

def axisGauge (i : Points I) : Gauge X := onAxis (z.u i) (z.du i)
def gauge := z.axisGauge + z.rest
def actual := z.family.base z.l z.gauge
def rate := z.family.rate z.l z.kt
def regular (i : Points I) := flat (z.family.k i) (z.η i) (z.r i) (z.gauge i)
def regularRate (i : Points I) := block (X:=X) (z.kt i) 0
def lapse (i : Points I) := z.kt i - 2 * z.family.k i * z.du i

variable (a : Frame X ι) (x y : Space X)
def difference (i : Points I) :=
  Base.baseline a.axial x y (z.actual i) (z.rate i) -
    Base.baseline a.axial x y (z.regular i) (z.regularRate i)
def uncut := z.family.uncut a z.l z.kt z.u z.du

theorem uncut_error (i : Points I) :
    z.difference a x y i = z.uncut a i x y -
      (gaugeLie x y ((z.actual i).shift,(z.actual i).metric) (z.rest i) -
        gaugeLie x y ((z.regular i).shift,(z.regular i).metric) (z.rest i)) := by
  unfold difference actual rate regular regularRate gauge uncut axisGauge
  rw [change_gauge,Pi.add_apply,flat_change,flat_eq,←uncut_eq,sub_sub_sub_comm]
  rfl

end Collar

end Ricci5.Kummer.Residual
