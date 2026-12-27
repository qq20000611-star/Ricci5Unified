import Ricci5.KummerConeRadialLaplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A scalar harmonic on the punctured four-cone vanishes with the same
negative weight at both ends, throughout the open interval between the
constant and fundamental-solution exponents. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.FlatCone
open Hopf

private theorem compact_shell (a b : ℝ) : IsCompact (mass ⁻¹' Icc a b) := by
  apply (isCompact_closedBall (0 : Source) (|b|+1)).of_isClosed_subset
    (isClosed_Icc.preimage mass_smooth.continuous)
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤|b|+1)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_le]
  have hu : mass x≤b := hx.2
  have hv := component_le_mass x i
  constructor <;> nlinarith [le_abs_self b,abs_nonneg b,sq_nonneg (x i+1),sq_nonneg (x i-1)]

private theorem barrier_ends {d s ε C : ℝ} (hsd : s<d) (hd : d<0) (hε : 0<ε) :
    ∃ a : ℝ, 0<a ∧ ∃ b : ℝ, ∀ t : ℝ, 0<t → (t<a ∨ b<t) →
      C*t^d ≤ ε*(1+t^s) := by
  have he0 : Tendsto (fun t : ℝ => C*t^(d-s)) (𝓝 0) (𝓝 0) := by
    simpa [Pi.mul_def, Real.zero_rpow (sub_pos.mpr hsd).ne'] using
      (((continuous_const (y:=C)).mul (Real.continuous_rpow_const (sub_pos.mpr hsd).le)).continuousAt (x:=0)).tendsto
  obtain ⟨a,ha,hsmall⟩ := Metric.mem_nhds_iff.mp (he0.eventually_lt_const hε)
  have hInfinity : Tendsto (fun t : ℝ => C*t^d) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C) (f:=atTop)).mul (tendsto_rpow_neg_atTop (neg_pos.mpr hd))
  obtain ⟨b,hlarge⟩ := eventually_atTop.mp (hInfinity.eventually_lt_const hε)
  refine ⟨a,ha,b,?_⟩
  intro t ht he
  have ht_s := Real.rpow_pos_of_pos ht s
  rcases he with he|he
  · have hsmall' : C*t^(d-s)<ε := hsmall (by simpa [dist_eq_norm,Real.norm_eq_abs,abs_of_pos ht] using he)
    have heq : t^d=t^(d-s)*t^s := by rw [← Real.rpow_add ht]; ring_nf
    rw [heq,← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_right hsmall'.le ht_s.le]
  · have hb := hlarge t he.le
    nlinarith [mul_nonneg hε.le ht_s.le]

private theorem nonpos_of_growth {f : Source → ℝ} {d : ℝ} (hd₁ : -1<d) (hd₂ : d<0)
    (hf : ∀ x, x≠0 → ContDiffAt ℝ 2 f x) (hΔ : ∀ x, x≠0 → lap f x=0)
    {C : ℝ} (hg : ∀ x, x≠0 → f x ≤ C*mass x^d) {x : Source} (hx : x≠0) : f x≤0 := by
  by_contra! hp
  let s : ℝ := (d-1)/2
  have hs₁ : -1<s := by dsimp [s]; linarith
  have hsd : s<d := by dsimp [s]; linarith
  have hs₂ := hsd.trans hd₂
  let B : Source → ℝ := fun y => 1+mass y^s
  have hB (y : Source) (hy : y≠0) : 0<B y :=
    add_pos zero_lt_one (Real.rpow_pos_of_pos (mass_pos hy) s)
  let ε := f x/(2*B x)
  have hε : 0<ε := div_pos hp (by have := hB x hx; positivity)
  let g : Source → ℝ := fun y => f y+(-ε)*B y
  have hgx : 0<g x := by
    dsimp [g,ε]; field_simp [(hB x hx).ne']; linarith
  obtain ⟨a,ha,b,H⟩ := barrier_ends (C:=C) hsd hd₂ hε
  let S := mass ⁻¹' Icc a b
  have outside (y : Source) (hy : y≠0) (ho : y∉S) : g y≤0 := by
    have he : mass y<a ∨ b<mass y := by
      simpa only [S,mem_preimage,mem_Icc,not_and_or,not_le] using ho
    have := (hg y hy).trans (H _ (mass_pos hy) he)
    dsimp [g,B]; linarith
  have hxS : x∈S := by by_contra h; exact (outside x hx h).not_gt hgx
  have nonzero {y : Source} (hy : y∈S) : y≠0 := fun he =>
    (ha.trans_le hy.1).ne' ((mass_eq_zero_iff y).mpr he)
  have hBs (y : Source) (hy : y≠0) : ContDiffAt ℝ 2 B y :=
    contDiffAt_const.add (radial_smooth s hy)
  have hgs (y : Source) (hy : y≠0) : ContDiffAt ℝ 2 g y :=
    (hf y hy).add (contDiffAt_const.mul (hBs y hy))
  obtain ⟨z,hz,hmax⟩ := (compact_shell a b).exists_isMaxOn ⟨x,hxS⟩
    (fun y hy => (hgs y (nonzero hy)).continuousAt.continuousWithinAt)
  have hz₀ := nonzero hz
  have hpos := hgx.trans_le (hmax hxS)
  have hlm : IsLocalMax g z := by
    filter_upwards [isOpen_ne.mem_nhds hz₀] with y hy
    by_cases h : y∈S
    · exact hmax h
    · exact (outside y hy h).trans hpos.le
  have hneg := lap_nonpos_at_max (hgs z hz₀) hlm
  have hBΔ : lap B z=4*s*(s+1)*mass z^(s-1) := by
    rw [show B=(fun y => (1:ℝ)+mass y^s) from rfl,
      lap_add contDiffAt_const (radial_smooth s hz₀),lap_const,zero_add,lap_radial s hz₀]
  rw [show g=(fun y => f y+(-ε)*B y) from rfl,
    lap_add (hf z hz₀) (contDiffAt_const.mul (hBs z hz₀)),
    hΔ z hz₀,zero_add,lap_scale,hBΔ] at hneg
  have hbneg : 4*s*(s+1)*mass z^(s-1)<0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hs₂)
      (by linarith)) (Real.rpow_pos_of_pos (mass_pos hz₀) _)
  exact (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hε) hbneg).not_ge hneg

/-- The exponent δ is with respect to the Euclidean radius, whose square is mass. -/
theorem harmonic_zero_of_weight {f : Source → ℝ} {δ C : ℝ} (h₁ : -2<δ) (h₂ : δ<0)
    (hf : ∀ x, x≠0 → ContDiffAt ℝ 2 f x) (hΔ : ∀ x, x≠0 → lap f x=0)
    (hg : ∀ x, x≠0 → |f x| ≤ C*mass x^(δ/2)) {x : Source} (hx : x≠0) : f x=0 := by
  have hd₁ : -1<δ/2 := by linarith
  have hd₂ : δ/2<0 := by linarith
  apply le_antisymm (nonpos_of_growth hd₁ hd₂ hf hΔ (fun y hy => (le_abs_self _).trans (hg y hy)) hx)
  have hn := nonpos_of_growth (f:=fun y => (-1)*f y) hd₁ hd₂
    (fun y hy => contDiffAt_const.mul (hf y hy)) (fun y hy => by rw [lap_scale,hΔ y hy,mul_zero])
    (C:=C) (fun y hy => by simpa using (neg_le_abs (f y)).trans (hg y hy)) hx
  linarith

end Ricci5.Kummer.FlatCone
