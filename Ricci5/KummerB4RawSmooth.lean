import Ricci5.KummerB4Coordinate
import Ricci5.KummerB4SmoothContraction

/-! # Continuity of classical flux derivatives for fixed nonzero step -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


namespace Raw
variable (a : Frame V ι)

theorem W_smooth : ContDiff ℝ 1 (fun r : Raw V => r.W a) := by
  unfold W vector u k back b g refInv
  fun_prop

theorem DW_smooth (v : V) : ContDiff ℝ 1 (fun r : Raw V => r.DW a v) := by
  simp only [DW,Pi.add_apply,Pi.smul_apply,vectorD,du,k,b,back,refInv,g]
  fun_prop

theorem smooth : ContDiff ℝ 1 (fun r : Raw V => r.first a) := by
  have hw := W_smooth a
  unfold first g b k
  fun_prop

theorem continuous_rate {Y : Type*} [TopologicalSpace Y] {r : Y → Raw V}
    (e : Continuous r) : CRate (fun y => (r y).rate a) := by
  refine ⟨fun x y => ?_, fun v x y => ?_,fun v => (DW_smooth a v).continuous.comp e⟩
  · simp only [rate,dt]
    fun_prop
  · exact (show ContDiff ℝ 1 (fun r : Raw V => dc r.b r.g v x y) from by
      unfold b g; fun_prop).continuous.comp e
end Raw
end Weak

end Ricci5.Kummer.Residual
