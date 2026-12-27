import Ricci5.KummerA5Marginal
import Ricci5.KummerA5Recent

/-! # The lag partition is exact up to and including the initial time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

variable {p : Params} {u : Point} {h : ℝ}

theorem share_nn (p : Params) (b h : ℝ) : 0 ≤ share p b h :=
  div_nonneg (cut_nn _) edgeMass_pos.le

theorem share_sum (d : 0 < h) (l : p.a*h ≤ p.length) :
    HasSum (fun i => share p (level p i) h) 1 := by
  let g (n : ℕ) := primitive (p.a*h / level p n ^ 2)
  have g0 : g 0 = 0 := by
    unfold g level; rw [scale_zero]
    exact primitive_off ((div_le_one (pow_pos p.base_pos _)).mpr (l.trans p.large_square))
  have step (i : ℕ) : share p (level p i) h = (g (i+1)-g i)/edgeMass := by
    unfold share cut g level
    rw [scale_succ,show p.a*h / (scale p.base i / 2) ^ 2 =
      4*(p.a*h / scale p.base i ^ 2) by rw [div_pow,div_div_eq_mul_div]; ring]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => share_nn _ _ _)]
  have z : Tendsto (fun n => (3:ℝ)*level p n ^ 2) atTop (𝓝 0) := by
    simpa [level] using! ((scale_lim p.base).pow 2).const_mul (3:ℝ)
  apply tendsto_const_nhds.congr'
  filter_upwards [z.eventually (gt_mem_nhds (mul_pos p.speed d))] with n hn
  have gn : g n = edgeMass := primitive_all
    ((le_div_iff₀ (pow_pos (level_pos _ _) _)).mpr hn.le)
  simp_rw [step]
  rw [←Finset.sum_div,Finset.sum_range_sub,gn,g0,sub_zero,div_self edgeMass_pos.ne']

theorem profile_sum (f : Fn) (a : u ∈ p.strip) (h : ℝ) :
    HasSum (fun i => profile p f u (level p i) h)
      ((Ioc 0 (u.1-p.t₀)).indicator (marginalHeat p f u) h) := by
  by_cases b : h ∈ Ioc 0 (u.1-p.t₀)
  · rw [indicator_of_mem b]
    have m : p.a*h ≤ p.length := mul_le_mul_of_nonneg_left
      (b.2.trans (sub_le_sub a.2 (le_refl p.t₀))) p.speed.le
    simpa only [one_mul,profile] using! (share_sum b.1 m).mul_right (marginalHeat p f u h)
  rw [indicator_of_notMem b]
  rcases le_or_gt h 0 with e|e
  · have z (i : ℕ) : share p (level p i) h = 0 := by
      have v := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos p.speed.le e) (sq_nonneg (level p i))
      rw [share,cut_lag.outside _ (fun m => (window_pos m).not_ge v),zero_div]
    simp [profile,z]
  have t : u.1-p.t₀ < h := lt_of_not_ge fun x => b ⟨e,x⟩
  have z (x : ℝ) : history p f u h x = 0 := by
    apply indicator_of_notMem
    intro w; exact (not_le.mpr (show u.1-h < p.t₀ by linarith)) w.1
  simp [profile,marginalHeat,z]

end Ricci5.Kummer.Terminal
