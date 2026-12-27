import Ricci5.KummerOuterPacket

/-! # Dyadic mean-value identity for punctured ancient heat solutions -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

structure Ancient (T : ℝ) (F : Field) where
  order : Order F
  time : Field
  space : Ix → Field
  second : Ix → Field
  first_time : Order time
  first_space : ∀ i, Order (space i)
  next_space : ∀ i, Order (second i)
  dt : Derives T none F time
  dx : ∀ i, Derives T (some i) F (space i)
  dxx : ∀ i, Derives T (some i) (space i) (second i)
  equation : ∀ y, y.1 < T → 0 < radius 0 y → time y = ∑ i, second i y
  regular : ∀ y, y.1 < T → 0 < radius 0 y → ContinuousAt F y

namespace Ancient
variable (r : Ancient T F)

theorem average (p : 0 < b) (a : z.1 ≤ T) :
    avg b K r.time z = ∑ i, avg b K (r.second i) z := by
  unfold avg
  rw [← integral_finsetSum _ (fun i _ => ((r.next_space i).sampled z p).band bandK)]
  apply integral_congr_ae
  filter_upwards [regular_ae (b⁻¹ • off z.2)] with y h
  rw [← Finset.mul_sum]
  by_cases d : y.1 ∈ window
  · exact congrArg (K y * ·) (r.equation _
      (lt_of_lt_of_le (sub_lt_self z.1 (mul_pos (sq_pos_of_pos p) (window_pos d))) a)
      (by rw [radius_delta z p]; positivity))
  rw [bandK.supported y d,zero_mul,zero_mul]

theorem twice (p : 0 < b) (a : z.1 ≤ T) (j : Ix) :
    avg b (pd (some j) (pd (some j) K)) F z = b^2 * avg b K (r.second j) z := by
  rw [transfer (r.dx j) r.order (r.first_space j) (bandK.diff _) p a,
    transfer (r.dxx j) (r.first_space j) (r.next_space j) bandK p a,cost,pow_one]
  ring

include r
theorem dyadic (p : 0 < b) (a : z.1 ≤ T) : approx (b/2) F z = approx b F z := by
  have e := avg_packet p r.order z
  simp only [r.twice p a,transfer r.dt r.order r.first_time bandK p a,cost,r.average p a,
    ← Finset.mul_sum,sub_self] at e
  rw [approx,approx,sub_eq_zero.mp e.symm]

theorem mean (p : 0 < b) (a : z.1 ≤ T) (n : ℕ) : approx (scale b n) F z = approx b F z := by
  induction n with
  | zero => rw [scale_zero]
  | succ n ih => rw [scale_succ,r.dyadic (scale_pos p n) a,ih]

end Ancient

end Ricci5.Outer
