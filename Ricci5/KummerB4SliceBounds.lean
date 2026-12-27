import Ricci5.KummerB4SliceData

/-! # Decay of the normalized first and second material derivatives -/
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
namespace Bounds
variable (h : z.Bounds d m)
include h
theorem nonneg (i : I) : 0 ≤ m i := h.shear.nonneg i

theorem form :
    H d m (fun i => (z.b i).firstForm (z.g i)) := by
  have e := ((Nearby.toZero h.shear h.decay).pair h.slice).map
    (P:=fun q => q.1.firstForm q.2) (by fun_prop)
  exact e.dist.congr fun i => by rw [frozen_form,sub_zero]

theorem acceleration (x y : X) :
    H d m (fun i => (z.b i).acceleration (z.g i) x y) := by
  have e := ((Nearby.toZero h.shear h.decay).pair h.slice).map
    (P:=fun q => q.1.acceleration q.2 x y) (by fun_prop)
  exact e.dist.congr fun i => by rw [frozen_acceleration,sub_zero]

theorem timeHH (x y : X) :
    H d m (fun i => Shift.timeHH (z.dt i) (z.c i) (z.dc i) (z.g i) x y) := by
  have e := ((Nearby.toZero h.time h.decay).pair
    ((Nearby.toZero h.vector h.decay).pair
      ((Nearby.toZero h.vertical h.decay).pair h.slice))).map
    (P:=fun q => Shift.timeHH q.1 q.2.1 q.2.2.1 q.2.2.2 x y) (by fun_prop)
  exact e.dist.congr fun _ => by simp [Shift.timeHH]

theorem ordinary :
    H d m (fun i => (z.g i).d axis) := by
  have e := h.slice.map (P:=fun t => t.d axis) (by fun_prop)
  refine e.dist.congr fun i => ?_
  have p : ((z.g i).leaf.product (z.k i)).d axis = 0 := by
    apply ContinuousLinearMap.ext; intro x
    apply ContinuousLinearMap.ext; intro y
    simp [Jet.product_d]
  rw [p,sub_zero]
end Bounds

end SliceData

end Ricci5.Kummer.Residual
