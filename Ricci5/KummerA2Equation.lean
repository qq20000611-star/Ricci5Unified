import Ricci5.KummerA2Volume

/-! # The exact telescoping relation before summing scales -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

variable {F : Field} {b : ℝ}

theorem avg_packet (b : ℝ) (f : Data F) (z : Y) :
    avg b (pd none K) F z -
      (∑ i, avg b (pd (some i) (pd (some i) K)) F z) =
    avg (b/2) R F z - avg b R F z := by
  rw [←double_packet b f z]
  have u := bandK.kernel
  have t := (f.sample b z).integrable (bandR.smooth.continuous.comp (continuous_δ 2))
    (rapid_double bandR.rapid)
  change Integrable (fun y => R (δ 2 y) * sample b F z y) at t
  unfold avg
  rw [←integral_finsetSum _ (fun i _ =>
        ((u.pd (some i)).pd (some i)).integrable f b z),
    ←integral_sub ((u.pd none).integrable f b z)
      (integrable_finsetSum _ (fun i _ => ((u.pd (some i)).pd (some i)).integrable f b z)),
    ←integral_const_mul,←integral_sub (t.const_mul _) (bandR.kernel.integrable f b z)]
  apply integral_congr_ae
  filter_upwards with y
  rw [←Finset.sum_mul,←sub_mul,←lap,packet_identity]
  ring

abbrev Tower := Word → Field

def piece (b : ℝ) (F : Field) (w : Word) (z : Y) :=
  b^2 / μ₀ * ((b^degree w)⁻¹ * avg b (jet K w) F z)

def approx (b : ℝ) (F : Field) (z : Y) := avg b R F z / μ₀

def second (i : Ix) : Word := [some i,some i]
def dt : Word := [none]
def P (V : Tower) (z : Y) := V dt z - ∑ i, V (second i) z

theorem piece_equation (p : 0 < b) (f : Data F) (z : Y) :
    P (piece b F) z = approx (b/2) F z - approx b F z := by
  simp only [P,piece,dt,second,degree_cons,cost,degree_nil,jet_cons,jet_nil]
  norm_num only
  simp only [←Finset.mul_sum,←mul_sub,avg_packet b f]
  unfold approx
  have m := mass_pos
  field_simp

theorem piece_derivative (p : 0 < b) (f : Data F) (w : Word) (i : Dir) :
    Along i (piece b F w) (piece b F (i::w)) := by
  intro z
  refine ((avg_diff (bandK.kernel.jet w) f p i z).const_mul
    ((b^degree w)⁻¹)).const_mul (b^2/μ₀) |>.congr_deriv ?_
  simp only [piece,jet_cons,degree_cons,pow_add,mul_inv]
  ring

end Ricci5.Kummer.AxisHeat
