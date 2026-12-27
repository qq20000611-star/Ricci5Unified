import Ricci5.KummerOuterAncient

/-! # Vanishing of the remote contribution in the approximate identity -/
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

def remote (d : ℝ) (z : Y) (F : Field) := (ball z d)ᶜ.indicator F

theorem small (p : 0 < b) (h : b ≤ 1) (y : Y) : ‖δ b y‖ ≤ b * size y := by
  simp only [δ,Prod.norm_def,norm_mul,Real.norm_of_nonneg (sq_nonneg b),
    norm_smul,Real.norm_of_nonneg p.le]
  exact max_le (mul_le_mul (pow_le_of_le_one p.le h (by decide))
    ((norm_fst_le y).trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _) p.le)
    (mul_le_mul_of_nonneg_left (size_space _) p.le)

theorem far (h : Growth F 0 n m M) (p : 0 < b) (k : b ≤ 1) (q : 0 < d) (z : Y) :
    Growth (sample b (remote d z F) z) (b⁻¹ • off z.2) (n+(m+1)) m
      (b * (M * (size z + 2)^n / d^(m+1))) := by
  have a := h.pos
  have u := size_pos z
  refine ⟨measurable_sample (h.meas.indicator measurableSet_ball.compl) b z,by positivity,h.order,?_⟩
  intro y r
  have l := size_pos y
  by_cases e : z - δ b y ∈ ball z d
  · rw [sample,remote,indicator_of_notMem (notMem_compl_iff.mpr e),abs_zero]
    positivity
  have j : d ≤ b * size y :=
    le_trans (by simpa only [mem_ball,dist_eq_norm,sub_right_comm z (δ b y) z,sub_self,
      zero_sub,norm_neg,not_lt] using e : d ≤ ‖δ b y‖) (small p k y)
  rw [sample,remote,indicator_of_mem (mem_compl e)]
  refine ((h.sampled z p).bound y r).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have g : size z+b^2+b ≤ size z+2 := by nlinarith
  calc
    _ ≤ M * (size z+2)^n * (b ^ m)⁻¹ * size y ^ n *
        ((b * size y)^(m+1)/d^(m+1)) := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr
        (pow_le_pow_left₀ q.le j _)))
      gcongr
    _ = _ := by rw [mul_pow,pow_add,pow_succ b]; field_simp; simp only [pow_add,mul_assoc]

theorem tail_lim (h : Order F) (p : 0 < b) (q : 0 < d) (z : Y) :
    Tendsto (fun i => avg (scale b i) R (remote d z F) z) atTop (𝓝 0) := by
  obtain ⟨n,m,M,g⟩ := h
  obtain ⟨C,a,w⟩ := bandR.rapid (n+(m+1)+8)
  let L := M * (size z+2)^n / d^(m+1)
  have e : Tendsto (fun i => C * (scale b i * L) * total) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using! (((scale_lim b).mul_const L).const_mul C).mul_const total
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ e
  filter_upwards [(scale_lim b).eventually (ge_mem_nhds zero_lt_one)] with i t
  exact bound (H:=R) (far g (scale_pos p i) t q z) (zero_le_one.trans a) w

end Ricci5.Outer
