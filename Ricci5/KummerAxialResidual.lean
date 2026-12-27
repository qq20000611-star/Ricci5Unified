import Ricci5.KummerAxialRicci
import Ricci5.PeriodicCapScale

/-! A uniform error in the axial equation bounds the oscillation of the
logarithm of the area coefficient around a circle, when the axial speed is
spatially constant. The existing heat seed violates every such bound. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Axial

variable {b : ℝ → ℝ} {period d E : ℝ}

/-- The speed d can be chosen freely at the given time. A critical point
of the periodic area controls d by the same residual bound. -/
theorem slope_sq_le_of_axial_error (hp : 0 < period) (hb : Differentiable ℝ b)
    (hper : Periodic b period) (herr : ∀ z, |d-2*(deriv b z / b z)^2| ≤ E) (z : ℝ) :
    (deriv b z / b z)^2 ≤ E := by
  obtain ⟨u,_,hu⟩ := exists_deriv_eq_zero hp hb.continuous.continuousOn (by simpa using (hper 0).symm)
  have hd := herr u
  rw [hu,zero_div,zero_pow (by decide : 2≠0),mul_zero,sub_zero] at hd
  have hl := (abs_le.mp (herr z)).1
  linarith [le_abs_self d]

theorem area_ratio_of_axial_error (hp : 0 < period) (hb : Differentiable ℝ b)
    (hpos : ∀ z, 0<b z) (hper : Periodic b period)
    (herr : ∀ z, |d-2*(deriv b z / b z)^2| ≤ E) {u v : ℝ} (huv : u<v) :
    b u ≤ Real.exp (Real.sqrt E * (v-u)) * b v := by
  let f := fun z => Real.log (b z)
  have hf (z : ℝ) : HasDerivAt f (deriv b z/b z) z :=
    (hb z).hasDerivAt.log (hpos z).ne'
  have hdiff : Differentiable ℝ f := fun z => (hf z).differentiableAt
  obtain ⟨w,_,hw⟩ := exists_deriv_eq_slope f huv hdiff.continuous.continuousOn hdiff.differentiableOn
  have hs := slope_sq_le_of_axial_error hp hb hper herr w
  have hab : |deriv b w/b w|≤Real.sqrt E := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hs
  rw [(hf w).deriv,eq_div_iff (sub_ne_zero.mpr huv.ne')] at hw
  have hlog : f u ≤ Real.sqrt E*(v-u)+f v := by
    nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp hab).1 (sub_nonneg.mpr huv.le)]
  have hexp := Real.exp_le_exp.mpr hlog
  simpa [f,Real.exp_add,Real.exp_log (hpos _)] using hexp

theorem constant_of_exact_axial_equation (hp : 0 < period) (hb : Differentiable ℝ b)
    (hpos : ∀ z, 0<b z) (hper : Periodic b period)
    (hflow : ∀ z, d = 2*(deriv b z / b z)^2) :
    d=0 ∧ ∀ u v, b u=b v := by
  have hz (z : ℝ) := slope_sq_le_of_axial_error (d:=d) (E:=0) hp hb hper
    (fun x => by rw [hflow x,sub_self,abs_zero]) z
  have hder (z : ℝ) : deriv b z=0 := by
    have q : deriv b z / b z=0 := by nlinarith [sq_nonneg (deriv b z/b z),hz z]
    exact (div_eq_zero_iff.mp q).resolve_right (hpos z).ne'
  refine ⟨by simp [hflow 0,hder],is_const_of_deriv_eq_zero hb hder⟩

open CircleHeat

/-- Squared radius of the Fourier heat seed, without differentiating
the square root of its norm at the terminal event. -/
def seedArea (m : ℕ) (lam s z : ℝ) := lam^2 * seedNorm (2*m) s z

theorem seedArea_eq (m : ℕ) (lam s z : ℝ) :
    seedArea m lam s z=(seedRadius m lam s z)^2 := by
  simp [seedArea,seedRadius,mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _),seedNorm]

private theorem seedArea_continuous (m : ℕ) (lam z : ℝ) : Continuous (fun s => seedArea m lam s z) := by
  have H (n : ℕ) := (jet_smooth 0 n 0 0).continuous.comp
    (continuous_id.prodMk (continuous_const (y:=z)))
  exact continuous_const.mul (Real.continuous_sqrt.comp (((H _).pow 2).add ((H _).pow 2)))

private theorem seedArea_periodic (m : ℕ) (lam s : ℝ) : Periodic (seedArea m lam s) (2*Real.pi) := by
  intro z
  simp only [seedArea,seedNorm,periodic 0 _ 0 s z]

private theorem seedArea_differentiable {m : ℕ} {lam s : ℝ}
    (h : ∀ z, 0 < seedArea m lam s z) : Differentiable ℝ (seedArea m lam s) := by
  intro z
  have hn : 0 < (jet 0 (2*m) 0 0 s z)^2+(jet 0 (2*m+1) 0 0 s z)^2 := by
    by_contra! he
    have h₀ := Real.sqrt_eq_zero_of_nonpos he
    have hm := h z
    simp [seedArea,seedNorm,h₀] at hm
  exact ((((jet_space 0 (2*m) 0 0 s z).differentiableAt.pow 2).add
    ((jet_space 0 (2*m+1) 0 0 s z).differentiableAt.pow 2)).sqrt hn.ne').const_mul (lam^2)

/-- Approaching the event, the value at z=0 dominates any fixed multiple
of the value at π/2. This uses the exact terminal data of the heat solution. -/
theorem seed_area_separation {m : ℕ} (hm : 0<m) {lam : ℝ} (hlam : 0<lam) (K : ℝ) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), K * seedArea m lam s (Real.pi/2) < seedArea m lam s 0 := by
  apply nhdsWithin_le_nhds
  apply (continuous_const.mul (seedArea_continuous m lam (Real.pi/2))).continuousAt.eventually_lt
    (seedArea_continuous m lam 0).continuousAt
  have hn : 2*m≠0 := by omega
  simp [seedArea,seedNorm,terminal,Real.cos_pi_div_two,hn]
  positivity

/-- Even a freely chosen spatially constant time derivative of the axial
entry cannot give a uniformly bounded axial residual for this seed. -/
theorem seed_forces_axial_error {m : ℕ} (hm : 0<m) {lam : ℝ} (hlam : 0<lam) (E : ℝ) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), ∀ d : ℝ, ∃ z : ℝ,
      E < |d-2*(deriv (seedArea m lam s) z / seedArea m lam s z)^2| := by
  obtain ⟨h,hh,hp⟩ := seed_radius_preterminal m hlam
  have hpre : ∀ᶠ s in 𝓝[<] (0:ℝ), s∈Ioo (-h) 0 :=
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi (-h),Ioi_mem_nhds (neg_lt_zero.mpr hh),by intro x hx; exact hx⟩)
  filter_upwards [hpre,seed_area_separation hm hlam (Real.exp (Real.sqrt E*(Real.pi/2-0)))] with s hs hgap
  intro d
  by_contra! hbound
  have hpos (z : ℝ) : 0 < seedArea m lam s z := by
    rw [seedArea_eq]
    exact sq_pos_of_pos (hp s hs z)
  exact (not_lt_of_ge (area_ratio_of_axial_error (by positivity : 0<2*Real.pi)
    (seedArea_differentiable hpos) hpos (seedArea_periodic m lam s) hbound
    (by positivity : (0:ℝ)<Real.pi/2))) hgap

end Ricci5.Kummer.Axial
