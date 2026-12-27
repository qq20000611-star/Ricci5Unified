import Ricci5.KummerOuterSample

/-! # The heat packet identity for poles of order below four -/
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

theorem Moderate.integral (f : Moderate F) (k : Rapid H) (h : Measurable H) :
    Integrable (fun y => H y * F y) := by
  obtain ⟨_,_,_,_,q⟩ := f
  exact q.integral k h

theorem transfer (e : Derives T i F G) (f : Order F) (g : Order G)
    (h : Band H) (p : 0 < b) (a : z.1 ≤ T) :
    avg b (pd i H) F z = b ^ cost i * avg b H G z := by
  let d := -(b^cost i)
  have w := (g.sampled z p).scale d
  have k := parts h ((f.sampled z p).band (h.diff i)) (w.band h)
    ((f.sampled z p).band h) (fun y l => e.sampled p a l)
  unfold avg
  rw [k]
  simp only [mul_left_comm (H _) d,integral_const_mul]
  rw [show d = -(b^cost i) from rfl,neg_mul,neg_neg]

theorem double_packet (p : 0 < b) (f : Order F) (z : Y) :
    (4*2^5)*avg b (fun y => R (δ 2 y)) F z = avg (b/2) R F z := by
  have a := (f.sampled z (half_pos p)).band bandR
  have t := (f.sampled z p).integral (rapid_double bandR.rapid)
    (bandR.smooth.continuous.comp (continuous_δ 2)).measurable
  have e : (fun y => R (δ 2 y) * sample (b/2) F z (δ 2 y)) =
      (fun y => R (δ 2 y) * sample b F z y) := by
    simp only [sample,δ_comp,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have v := integrate_double a (by rw [e]; exact t)
  rw [e] at v
  exact v

theorem avg_packet (p : 0 < b) (f : Order F) (z : Y) :
    avg b (pd none K) F z -
      (∑ i, avg b (pd (some i) (pd (some i) K)) F z) =
    avg (b/2) R F z - avg b R F z := by
  rw [←double_packet p f z]
  have u := (f.sampled z p)
  have t := u.integral (rapid_double bandR.rapid)
    (bandR.smooth.continuous.comp (continuous_δ 2)).measurable
  change Integrable (fun y => R (δ 2 y) * sample b F z y) at t
  unfold avg
  rw [←integral_finsetSum _ (fun i _ =>
        u.band ((bandK.diff (some i)).diff (some i))),
    ←integral_sub (u.band (bandK.diff none))
      (integrable_finsetSum _ (fun i _ => u.band ((bandK.diff (some i)).diff (some i)))),
    ←integral_const_mul,←integral_sub (t.const_mul _) (u.band bandR)]
  apply integral_congr_ae
  filter_upwards with y
  rw [←Finset.sum_mul,←sub_mul,←lap,packet_identity]
  ring

end Ricci5.Outer
