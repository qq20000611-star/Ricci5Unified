import Ricci5.KummerA3Length

/-! # Quantitative freezing for any sequence of points in bounded rescaled windows -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace LogScale
variable {f ℓ : ℝ → ℝ} {C b q : ℝ}

theorem Path.ratio {ι : Type*} {l : Filter ι} {f L : ι → ℝ → ℝ} {β q : ι → ℝ}
    (hc : 0 ≤ C) (lim : Tendsto q l (𝓝 0))
    (paths : ∀ᶠ i in l, 0 ≤ β i ∧ β i / L i 0 ≤ q i ∧
      Path (L i) (L i) C (β i) ∧ Path (L i) (f i) C (β i)) :
    Tendsto (fun i => f i 1 / f i 0) l (𝓝 1) := by
  have small : Tendsto (fun i => rate C (2*q i)) l (𝓝 0) := by
    simpa only [rate,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using
      ((lim.const_mul 2).add ((lim.const_mul 2).pow 2)).const_mul C
  have t : Tendsto (fun i => Real.log (f i 1 / f i 0)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ small
    filter_upwards [paths,small.eventually (gt_mem_nhds
        (Real.log_pos (by norm_num : (1:ℝ)<2)))] with i hi he
    exact hi.2.2.1.change hi.2.2.2 hc hi.1 hi.2.1 he
  have lim' := Real.continuous_exp.continuousAt.tendsto.comp t
  rw [Real.exp_zero] at lim'
  refine lim'.congr' ?_
  filter_upwards [paths] with i hi
  have h := hi.2.2.2.pos
  exact Real.exp_log (div_pos (h 1 (right_mem_Icc.mpr zero_le_one))
    (h 0 (left_mem_Icc.mpr zero_le_one)))

theorem amplitude {ι : Type*} {l : Filter ι} {a a' L L' : ι → ℝ} (p : ℝ)
    (pos : ∀ i, 0 < a i) (pos' : ∀ i, 0 < a' i)
    (ha : Tendsto (fun i => a' i / a i) l (𝓝 1))
    (hl : Tendsto (fun i => L' i / L i) l (𝓝 1)) :
    Tendsto (fun i => (a' i ^ p / L' i ^ 2) / (a i ^ p / L i ^ 2)) l (𝓝 1) := by
  have lim := (ha.rpow_const (p:=p) (Or.inl one_ne_zero)).div (hl.pow 2) (by norm_num)
  simp only [Real.one_rpow,one_pow,div_one] at lim
  refine lim.congr fun i => ?_
  simp only [Pi.div_apply]
  rw [Real.div_rpow (pos' i).le (pos i).le, div_pow]
  ring

end LogScale

end Ricci5.Kummer.MovingCap
