import Ricci5.KummerA2Samples

/-! # The two elementary estimates inside a tube of fixed radius -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def packetCost := kernelCost * 64
theorem packetCost_pos : 0 < packetCost := mul_pos kernelCost_pos (by norm_num)

variable {r : Radius} {T a θ M b t : ℝ} {F : Field} {z : Y} {w : Word}

theorem eight_bound {p : ℝ} (l : p ≤ 2) (d : 0 < t) :
    (8*t)^p ≤ 64 * t^p := by
  rw [Real.mul_rpow (by norm_num) d.le]
  have k := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) l
  rw [Real.rpow_two] at k
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

namespace Weighted
variable (f : Weighted r T a θ M F)
include f

theorem piece_size (l : degree w ≤ 5) (d : 0 < b) (g : 0 < t)
    (x : r.ρ z.2 + b ≤ 8*t) :
    |piece b F w z| ≤ packetCost * M * t^(1+θ) * b^(2 - (degree w:ℝ)) := by
  have m := f.nn
  have e := value_packet (F:=F) (z:=z) (r:=0) (M:=M*(8*t)^(1+θ)) d (by positivity) l
    (fun y => by rw [Real.rpow_zero,mul_one]; exact f.sample_bound d x y)
  rw [add_zero] at e
  apply e.trans
  rw [packetCost,show kernelCost*64*M*t^(1+θ) = kernelCost*(M*(64*t^(1+θ))) by ring]
  have := kernelCost_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (eight_bound f.exp.theta.two.le g) m) (by positivity)) (by positivity)

theorem piece_space (s : HasSpace w) (l : degree w ≤ 5) (d : 0 < b) (g : 0 < t)
    (x : r.ρ z.2 + b ≤ 8*t) :
    |piece b F w z| ≤ packetCost * M * t^(1+θ-a) * b^(orders 2 a w) := by
  have m := f.nn
  have e := diff_packet (z:=z) (r:=a) (M:=M*(8*t)^(1+θ-a)) d (by positivity)
    f.rough.data s l (f.frozen_bound d x)
  apply e.trans
  rw [packetCost,show kernelCost*64*M*t^(1+θ-a) = kernelCost*(M*(64*t^(1+θ-a))) by ring]
  simp only [orders,Nat.cast_ofNat]
  have := kernelCost_pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (eight_bound (by linarith [f.exp.lt,f.exp.pos]) g) m)
    (by positivity)) (by positivity)

theorem piece_near (l : degree w ≤ 5) (d : 0 < b) (x : r.ρ z.2 ≤ 3*b) :
    |piece b F w z| ≤ packetCost * M * b^(orders 3 θ w) := by
  have u := f.piece_size l d d (z:=z) (by linarith)
  rw [mul_assoc (packetCost*M),←Real.rpow_add d] at u
  rw [orders,Nat.cast_ofNat,show (3:ℝ)+θ-degree w = 1+θ+(2-degree w : ℝ) by ring]
  exact u
end Weighted

end Ricci5.Kummer.AxisHeat
