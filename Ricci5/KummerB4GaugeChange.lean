import Ricci5.KummerB4GaugeAction
import Ricci5.KummerB4SmoothBaseline

/-! # Cancellation of the retained axis gauge against the flat background -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace SliceData
variable {z : SliceData I X}
variable (a : Frame X ι) (x y : Space X) (z : SliceData I X)

theorem change_gauge (l : I → ℝ) (kt : Points I → ℝ) (U V : Points I → Gauge X)
    (i : Points I) :
    Base.baseline a.axial x y (z.base l (U+V) i) (z.rate l kt i) =
    Base.baseline a.axial x y (z.base l U i) (z.rate l kt i) -
      gaugeLie x y (z.shifted l i,z.stretched l i) (V i) := by
  have e := gauge_add x y (U i) (V i) (z.shifted l i) (z.stretched l i)
  simp only [Base.baseline,Base.evaluate,Shift.operator,base,Base.shift,Base.metric,
    Base.sharp,Base.speed,Base.drift,Pi.add_apply]
  unfold gaugeLie at e ⊢
  rw [e,sub_sub]

theorem flat_change (k kt : ℝ) (η : Form X) (r : Sharp X) (U V : Gauge X) :
    Base.baseline a.axial x y (flat k η r (U+V)) (block kt 0) =
    Base.baseline a.axial x y (flat k η r U) (block kt 0) -
    gaugeLie x y (0,Jet.const (block k η)) V := by
  have e := gauge_add x y U V 0 (Jet.const (block k η))
  unfold gaugeLie at e ⊢
  simp only [Base.baseline,Base.evaluate,Shift.operator,flat,Base.shift,Base.metric,
    Base.sharp,Base.speed,Base.drift]
  rw [e,sub_sub]

end SliceData

end Ricci5.Kummer.Residual
