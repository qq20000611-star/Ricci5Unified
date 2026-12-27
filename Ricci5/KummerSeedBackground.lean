import Ricci5.KummerAxialEvolution

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! An actual admissible Kummer background for the Fourier seed. All object
choices have the same two scalar parameters, fixed here by a=R⁸ and S=R². -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Axial
open LocalMetric CircleHeat

private theorem radius_uniform (m : ℕ) : ∃ B : ℝ, 0<B ∧ ∀ s ∈ Icc (-1:ℝ) 0, ∀ z : ℝ,
    Real.sqrt (seedNorm (2*m) s z) ≤ B := by
  let f := fun p : ℝ × ℝ => Real.sqrt (seedNorm (2*m) p.1 p.2)
  have hf : Continuous f := Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
    (((jet_smooth 0 _ 0 0).continuous.pow 2).add ((jet_smooth 0 _ 0 0).continuous.pow 2)))
  let p := 2*Real.pi
  have hp : 0<p := by dsimp [p]; positivity
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1:ℝ) 0 ×ˢ Icc 0 p)).bddAbove_image hf.continuousOn
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro s hs z
  let y := toIcoMod hp 0 z
  let k := toIcoDiv hp 0 z
  have hy : y ∈ Ico 0 p := by simpa using toIcoMod_mem_Ico hp 0 z
  have hr : y+k•p=z := toIcoMod_add_toIcoDiv_zsmul hp 0 z
  have hper : Periodic (fun u => f (s,u)) p := by
    intro u; simp only [f,seedNorm,p,periodic 0 _ 0 s u]
  change f (s,z) ≤ _
  rw [←hr]
  exact (hper.zsmul k y).le.trans ((hB (mem_image_of_mem f ⟨hs,⟨hy.1,hy.2.le⟩⟩)).trans (le_max_left _ _))

private theorem radius_smooth {m : ℕ} {lam s : ℝ}
    (h : ∀ z, 0<seedRadius m lam s z) : ContDiff ℝ 2 (seedRadius m lam s) := by
  let F := fun z => (jet 0 (2*m) 0 0 s z)^2+(jet 0 (2*m+1) 0 0 s z)^2
  have hinc : ContDiff ℝ 2 (fun z : ℝ => (s,z)) := contDiff_const.prodMk contDiff_id
  have hf (n : ℕ) :=
    ((jet_smooth 0 n 0 0).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).comp
      hinc
  have hn (z : ℝ) : 0<F z := by
    by_contra! he
    have hle := Real.sqrt_eq_zero_of_nonpos he
    have hz := h z
    change 0<lam*Real.sqrt (Real.sqrt (F z)) at hz
    simp [hle] at hz
  have hF : ContDiff ℝ 2 F := ((hf (2*m)).pow 2).add ((hf (2*m+1)).pow 2)
  exact contDiff_const.mul ((hF.sqrt (fun z => (hn z).ne')).sqrt (fun z => (Real.sqrt_pos.mpr (hn z)).ne'))

/-- For all small positive amplitudes, every sufficiently late preterminal
slice admits an actual compact Kummer background at the prescribed radius. -/
theorem seed_background_exists (m : ℕ) : ∃ L : ℝ, 0<L ∧ ∀ lam∈Ioo 0 L,
    ∀ᶠ s in 𝓝[<] (0:ℝ), ∃ P : ℝ → BackgroundScale,
      (∀ z, (P z).a=seedRadius m lam s z) ∧ ContDiff ℝ 2 (fun z => (P z).a) ∧
      Continuous (fun z => (P z).S) ∧ (∀ z, (P z).S^4=(P z).a) := by
  obtain ⟨ε,hε,hadm⟩ := small_background_scales
  obtain ⟨B,hB,hbound⟩ := radius_uniform m
  refine ⟨ε^8/B,div_pos (pow_pos hε _) hB,?_⟩
  intro lam hlam
  obtain ⟨h,hh,hp⟩ := seed_radius_preterminal m hlam.1
  have hpre : ∀ᶠ s in 𝓝[<] (0:ℝ), s∈Ioo (-h) 0 :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi (-h),Ioi_mem_nhds (neg_lt_zero.mpr hh),by intro x hx; exact hx⟩
  have hlate : ∀ᶠ s in 𝓝[<] (0:ℝ), (-1:ℝ)<s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1:ℝ)<0))
  filter_upwards [hpre,hlate] with s hs hs1
  let a := seedRadius m lam s
  let R := fun z => Real.sqrt (Real.sqrt (Real.sqrt (a z)))
  have ha (z : ℝ) : 0<a z := hp s hs z
  have hr (z : ℝ) : 0<R z := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (ha z)))
  have hpow (z : ℝ) : (R z)^8=a z := by
    have hdouble (x : ℝ) : x^8=((x^2)^2)^2 := by ring
    rw [hdouble]
    dsimp only [R]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (ha z).le]
  have hfit (z : ℝ) : R z<ε := by
    have hlt := (lt_div_iff₀ hB).mp hlam.2
    have hupper : a z ≤ lam*B := mul_le_mul_of_nonneg_left (hbound s ⟨hs1.le,hs.2.le⟩ z) hlam.1.le
    by_contra! he
    have hcomp := pow_le_pow_left₀ hε.le he 8
    linarith [hpow z]
  choose P hPa hPS using fun z => hadm (R z) ⟨hr z,hfit z⟩
  have he (z : ℝ) : (P z).a=a z := (hPa z).trans (hpow z)
  have hsm := radius_smooth (hp s hs)
  have hR : Continuous R :=
    Real.continuous_sqrt.comp (Real.continuous_sqrt.comp (Real.continuous_sqrt.comp hsm.continuous))
  refine ⟨P,he,(funext he).symm ▸ hsm,(funext hPS).symm ▸ hR.pow 2,?_⟩
  intro z; rw [hPS,hPa]; ring

/-- On actual admissible backgrounds, the axial error exceeds every bound
for every spatially constant choice of the axial metric rate. -/
theorem seed_realizes_unbounded_axial_error {m : ℕ} (hm : 0<m) :
    ∃ L : ℝ, 0<L ∧ ∀ lam∈Ioo 0 L, ∀ E : ℝ, ∀ᶠ s in 𝓝[<] (0:ℝ),
      ∃ P : ℝ → BackgroundScale, (∀ z, (P z).a=seedRadius m lam s z) ∧
      (∀ z, (P z).S^4=(P z).a) ∧ ∀ d : ℝ, ∃ z : ℝ,
      E < |d+2*ricci (capBlock (fun _ => 1) P) (axis z) 0 0| := by
  obtain ⟨L,hL,h⟩ := seed_background_exists m
  refine ⟨L,hL,?_⟩
  intro lam hlam E
  filter_upwards [h lam hlam,seed_capBlock_residual hm hlam.1 E] with s hs he
  obtain ⟨P,hp,ha,hS,hR⟩ := hs
  exact ⟨P,hp,hR,he P hp ha hS (fun _ => 1) contDiff_const (fun _ => zero_lt_one)⟩

end Ricci5.Kummer.Axial
