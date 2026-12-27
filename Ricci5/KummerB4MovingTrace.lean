import Ricci5.KummerB4Parallel

/-! # Invariance of a differentiated trace under a moving basis -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

variable {g : Jet V} {b : Sharp V}

/-- Simultaneous change of both covariant slots. -/
def slotsD (T : Form V) (L : Lin V V) : Form V :=
  slot2 x y => T (L x) y + T x (L y)

theorem slotsD_apply (T : Form V) (L : Lin V V) (x y : V) :
    slotsD T L x y = T (L x) y + T x (L y) := rfl

theorem slot_deriv (m : g.Metric b) (L : Lin V V) (D : Form V) (l : Dual V) :
    derivInv b (D - slotsD g.val L) l =
    derivInv b D l + L (b l) + b (l.comp L) := by
  apply m.ext
  intro z
  simp only [derivInv_apply,map_add,map_neg,neg_apply,add_apply,m.right,sub_apply,
    slotsD_apply,ContinuousLinearMap.comp_apply]
  ring

theorem trace_change (m : g.Metric b) (a : Frame V ι) (L : Lin V V)
    (T D U : Form V) :
    a.trace b (U - slotsD T L) + a.trace (derivInv b (D - slotsD g.val L)) T =
    a.trace b U + a.trace (derivInv b D) T := by
  simp only [Frame.trace,sub_apply,slotsD_apply,slot_deriv m,map_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,a.slide T b L]
  ring

end Ricci5.Kummer.Residual
