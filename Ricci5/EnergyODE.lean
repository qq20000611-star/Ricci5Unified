import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Positive-time energy estimates. Heat kernels may start from a point mass,
so no finite initial squared L² norm is used. -/

noncomputable section
open Filter Set Topology
namespace Ricci5

private theorem near_zero_mem {H : ℝ} (hH : 0 < H) : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioc 0 H := by
  have hs : ∀ᶠ u in 𝓝[>] (0:ℝ), u < H := (eventually_lt_nhds hH).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  exact (hp.and hs).mono fun _ h => ⟨h.1, h.2.le⟩

private theorem exp_linear_deriv (b u : ℝ) :
    HasDerivAt (fun v : ℝ => Real.exp (b*v)) (Real.exp (b*u)*b) u := by
  simpa using ((hasDerivAt_id u).const_mul b).exp

/-- An initial unit mass given only as a right limit. -/
theorem mass_bound_of_derivative {H κ : ℝ} (hH : 0 < H) {m d : ℝ → ℝ}
    (hcont : ContinuousOn m (Ioc 0 H)) (hinit : Tendsto m (𝓝[>] 0) (𝓝 1))
    (hd : ∀ u ∈ Ioo 0 H, HasDerivAt m (d u) u)
    (hgr : ∀ u ∈ Ioo 0 H, d u ≤ κ*m u) : m H ≤ Real.exp (κ*H) := by
  let F (u : ℝ) := Real.exp (-κ*u)*m u
  have hfc : ContinuousOn F (Ioc 0 H) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont
  have hfd u (hu : u ∈ Ioo 0 H) := (exp_linear_deriv (-κ) u).mul (hd u hu)
  have hant : AntitoneOn F (Ioc 0 H) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _) hfc
    · rw [interior_Ioc]
      exact fun u hu => (hfd u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro u hu
      change deriv ((fun v => Real.exp (-κ*v)) * m) u ≤ 0
      rw [(hfd u hu).deriv]
      nlinarith only [mul_le_mul_of_nonneg_left (hgr u hu) (Real.exp_pos (-κ*u)).le]
  have hinitF : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have h := ((exp_linear_deriv (-κ) 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hinit
    simpa [F] using h
  have hend : F H ≤ 1 := ge_of_tendsto hinitF
    ((near_zero_mem hH).mono fun u hu => hant hu ⟨hH, le_rfl⟩ hu.2)
  change Real.exp (-κ*H)*m H ≤ 1 at hend
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div] at hend
  simpa using (div_le_iff₀ (Real.exp_pos _)).mp hend

/-- A Nash differential inequality gives the five-dimensional squared L²
smoothing rate, even if the energy diverges as elapsed time decreases to zero. -/
theorem nash_energy_decay {H B c : ℝ} {E d : ℝ → ℝ} (hH : 0 < H) (hB : 0 ≤ B) (hc : 0 < c)
    (hpos : ∀ u ∈ Ioc 0 H, 0 < E u) (hcont : ContinuousOn E (Ioc 0 H))
    (hd : ∀ u ∈ Ioo 0 H, HasDerivAt E (d u) u)
    (hineq : ∀ u ∈ Ioo 0 H, d u ≤ B*E u - c*E u ^ (7/5 : ℝ)) :
    E H ≤ Real.exp (B*H) * ((2/5 : ℝ)*c*H) ^ (-(5/2) : ℝ) := by
  let b := (2/5 : ℝ)*B
  let W (u : ℝ) := Real.exp (b*u) * E u ^ (-(2/5) : ℝ)
  have hwc : ContinuousOn W (Ioc 0 H) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hcont.rpow_const fun u hu => Or.inl (hpos u hu).ne')
  have hw u (hu : u ∈ Ioo 0 H) := (exp_linear_deriv b u).mul
    ((hd u hu).rpow_const (p := -(2/5 : ℝ)) (Or.inl (hpos u ⟨hu.1, hu.2.le⟩).ne'))
  have hwl u (hu : u ∈ Ioo 0 H) : (2/5 : ℝ)*c ≤ deriv W u := by
    have he := hpos u ⟨hu.1, hu.2.le⟩
    have h1 : E u ^ (-(7/5) : ℝ) * E u = E u ^ (-(2/5) : ℝ) := by
      rw [← Real.rpow_add_one he.ne']; norm_num
    have h2 : E u ^ (-(7/5) : ℝ) * E u ^ (7/5 : ℝ) = 1 := by
      rw [← Real.rpow_add he]; norm_num
    have heq : b*E u ^ (-(2/5) : ℝ) + (B*E u-c*E u ^ (7/5 : ℝ))*
        (-(2/5):ℝ)*E u ^ (-(7/5):ℝ) = (2/5)*c := by
      calc
        _ = (2/5)*B*(E u ^ (-(2/5):ℝ) - E u ^ (-(7/5):ℝ)*E u) +
            (2/5)*c*(E u ^ (-(7/5):ℝ)*E u ^ (7/5:ℝ)) := by dsimp [b]; ring
        _ = _ := by rw [h1, h2]; ring
    have hterm := mul_le_mul_of_nonneg_right (hineq u hu)
      (show 0 ≤ (2/5 : ℝ)*E u ^ (-(7/5):ℝ) by positivity)
    have hlocal : (2/5)*c ≤ b*E u ^ (-(2/5):ℝ) + d u*(-(2/5))*E u ^ (-(7/5):ℝ) := by
      linarith only [heq, hterm]
    have he1 : 1 ≤ Real.exp (b*u) := Real.one_le_exp (mul_nonneg
      (mul_nonneg (by norm_num) hB) hu.1.le)
    rw [show deriv W u = _ from (hw u hu).deriv, show (-(2/5):ℝ)-1 = -(7/5) by norm_num]
    calc
      (2/5)*c ≤ Real.exp (b*u)*((2/5)*c) := le_mul_of_one_le_left (by positivity) he1
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlocal (Real.exp_pos _).le).trans_eq (by ring)
  have hslope := (convex_Ioc (𝕜 := ℝ) 0 H).mul_sub_le_image_sub_of_le_deriv hwc
    (by rw [interior_Ioc]; exact fun u hu => (hw u hu).differentiableAt.differentiableWithinAt)
    (by rwa [interior_Ioc])
  have hlim : Tendsto (fun u : ℝ => ((2/5)*c)*(H-u)) (𝓝[>] 0) (𝓝 (((2/5)*c)*H)) := by
    have h : Continuous (fun u : ℝ => ((2/5)*c)*(H-u)) := by fun_prop
    simpa using (h.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hbar : ((2/5)*c)*H ≤ W H := by
    apply le_of_tendsto hlim
    filter_upwards [near_zero_mem hH] with u hu
    exact (hslope u hu H ⟨hH, le_rfl⟩ hu.2).trans (sub_le_self _ (mul_nonneg
      (Real.exp_pos _).le (Real.rpow_nonneg (hpos u hu).le _)))
  have hEH := hpos H ⟨hH, le_rfl⟩
  have hbase : 0 < (2/5 : ℝ)*c*H := by positivity
  have hlog := Real.log_le_log hbase hbar
  change Real.log _ ≤ Real.log (Real.exp (b*H)*E H ^ (-(2/5):ℝ)) at hlog
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hEH _).ne', Real.log_exp,
    Real.log_rpow hEH] at hlog
  apply (Real.log_le_log_iff hEH (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hbase _))).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hbase _).ne',
    Real.log_exp, Real.log_rpow hbase]
  dsimp [b] at hlog
  linarith only [hlog]

end Ricci5
