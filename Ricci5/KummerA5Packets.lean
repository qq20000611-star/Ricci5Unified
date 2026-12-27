import Ricci5.KummerA5Sampling

/-! # The exact packet identity for unbounded integrable data -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

namespace Tempered
variable {F H : Field} {b : ℝ} (a : Tempered F)
include a

theorem diff (k : Kernel H) (d : 0 < b) (i : Dir) (z : Y) :
    HasDerivAt (fun t => avg b H F (line z (dir i) t))
      ((b^cost i)⁻¹ * avg b (pd i H) F z) 0 := by
  have r := ((a.sampled d z).derivative k i).scomp_of_eq (0:ℝ)
    ((hasDerivAt_id' (0:ℝ)).const_mul ((b^cost i)⁻¹)) (by simp)
  simp only [mul_one,smul_eq_mul] at r
  refine r.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have j : line z (dir i) t = z + δ b (((b^cost i)⁻¹*t) • dir i) := by
    rw [δ_smul,δ_dir,smul_smul,mul_comm _ (b^cost i),mul_inv_cancel_left₀
      (pow_ne_zero (cost i) d.ne')]
    rfl
  dsimp only
  rw [j,avg_translate]
  rfl

theorem piece_diff (d : 0 < b) (w : Word) (i : Dir) :
    Along i (piece b F w) (piece b F (i::w)) := by
  intro z
  refine ((a.diff (bandK.kernel.jet w) d i z).const_mul
    ((b^degree w)⁻¹)).const_mul (b^2/μ₀) |>.congr_deriv ?_
  simp only [piece,jet_cons,degree_cons,pow_add,mul_inv]
  ring

theorem edge_double (d : 0 < b) (z : Y) :
    (4*2^5)*avg b (fun y => R (δ 2 y)) F z = avg (b/2) R F z := by
  have h := a.packet bandR.kernel (half_pos d) z
  have e : (fun y => R (δ 2 y) * sample (b/2) F z (δ 2 y)) =
      (fun y => R (δ 2 y) * sample b F z y) := by
    simp only [sample,δ_comp,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have v := integrate_double h (dilate_int (by norm_num) h)
  rw [e] at v
  exact v

theorem edge_defect (d : 0 < b) (z : Y) :
    avg b (pd none K) F z - (∑ i, avg b (pd (some i) (pd (some i) K)) F z) =
      avg (b/2) R F z - avg b R F z := by
  rw [←a.edge_double d z]
  have u := bandK.kernel
  have t := (a.sampled d z).integrable (rapid_double bandR.rapid)
    (bandR.smooth.continuous.comp (continuous_δ 2)).measurable
  change Integrable (fun y => R (δ 2 y) * sample b F z y) at t
  unfold avg
  rw [←integral_finsetSum _ (fun i _ => a.packet ((u.pd (some i)).pd (some i)) d z),
    ←integral_sub (a.packet (u.pd none) d z)
      (integrable_finsetSum _ (fun i _ => a.packet ((u.pd (some i)).pd (some i)) d z)),
    ←integral_const_mul,←integral_sub (t.const_mul _) (a.packet bandR.kernel d z)]
  apply integral_congr_ae
  filter_upwards with y
  rw [←Finset.sum_mul,←sub_mul,←lap,packet_identity]
  ring

theorem equation (d : 0 < b) (z : Y) :
    P (piece b F) z = approx (b/2) F z - approx b F z := by
  simp only [P,piece,dt,second,degree_cons,cost,degree_nil,jet_cons,jet_nil]
  norm_num only
  simp only [←Finset.mul_sum,←mul_sub,a.edge_defect d]
  unfold approx
  have m := mass_pos
  field_simp
end Tempered

end Ricci5.Kummer.Terminal
