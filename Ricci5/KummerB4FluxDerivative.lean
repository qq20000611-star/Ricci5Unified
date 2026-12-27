import Ricci5.KummerB4HasRate

/-! # The strong divergence identity as four groups of line derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


variable {r : Chart V → Value V} {d : Chart V → Rate V} {p : Chart V}
variable (a : Frame V ι) (x y : V)

omit [FiniteDimensional ℝ V] in
theorem HasRate.flux (h : HasRate r d p) (i : Term ι) :
    HasLineDerivAt ℝ (fun q => (r q).flux a x y i) ((r p).derivative a x y (d p) i)
      p (direction a x y i) := by
  match i with
  | none => exact h.time x y
  | some none =>
    have s := HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => h.con y x (a.e i) (a.l i)
    have e := ((h.twice x).neg.mul s).sub (h.x_flux x y)
    simpa only [Pi.neg_apply,neg_zero,zero_mul,zero_add,step_zero] using! e
  | some (some none) => exact (h.y_flux x y).neg
  | some (some (some i)) =>
    have e := (h.twice (a.e i)).mul (h.con y (a.e i) x (a.l i))
    simpa only [zero_mul,zero_add,step_zero] using! e
end Weak

end Ricci5.Kummer.Residual
