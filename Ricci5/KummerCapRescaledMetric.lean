import Ricci5.EguchiHansonExhaustion
import Ricci5.KummerGlobalBackground

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact rescaling of the actual Kummer background on a cap chart, up to
and including the zero section. All derivatives of the pulled-back normalized
quadratic form are uniformly bounded on any fixed compact coordinate patch. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.CapScale
open CanonicalForm CapMetric

/-- The cone radius changes by a; the line-bundle fibre coordinate by a². -/
def dilate (a : ℝ) (p : C2) : C2 := (p.1,(a^2:ℝ) • p.2)

theorem dilate_continuous (a : ℝ) : Continuous (dilate a) :=
  by unfold dilate; fun_prop

theorem dilate_derivative (a : ℝ) (p v : C2) :
    fderiv ℝ (dilate a) p v=dilate a v := by
  let L : C2 →L[ℝ] C2 := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    ((a^2) • ContinuousLinearMap.snd ℝ ℂ ℂ)
  exact congrArg (fun f : C2 →L[ℝ] C2 => f v) (L.hasFDerivAt.fderiv (x:=p))

theorem dilate_radius (a : ℝ) (p : C2) : radiusSq (dilate a p)=a^2*radiusSq p := by
  simp only [dilate,radiusSq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a),mul_assoc]

theorem dilate_vertical (a : ℝ) (p v : C2) :
    vertical (dilate a p) (dilate a v)=(a^2:ℝ) • vertical p v := by
  simp only [dilate,vertical,coefficient,Complex.real_smul]
  ring

theorem core_momentum {a S : ℝ} (ha : 0<a) (hS : 0<S) {p : C2} (hx : a^2*radiusSq p<S) :
    capQ a S (dilate a p)=a^2*EHMaximum.Q 1 p ∧ capD a S (dilate a p)=1 := by
  have h := Radial.inner_model a hS hx
  simp only [capQ,capD,dilate_radius]
  refine ⟨h.1.trans ?_,h.2⟩
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (EHMaximum.Q_pos (by norm_num : (0:ℝ)<1) p).le)).mp
  have he : fibreSquare p=(radiusSq p)^2 := (radiusSq_square p).symm
  rw [Real.sq_sqrt (by positivity),EHMaximum.Q,mul_pow (a^2) (Real.sqrt _) 2,
    Real.sq_sqrt (by linarith [fibreSquare_nonneg p]),he]
  ring

def unitEnergy (p v : C2) : ℝ := energy (EHMaximum.Q 1 p) 1 p v

theorem core_energy {a S : ℝ} (ha : 0<a) (hS : 0<S) {p : C2} (hx : a^2*radiusSq p<S) (v : C2) :
    backgroundEnergy a S (dilate a p) (fderiv ℝ (dilate a) p v)=a^2*unitEnergy p v := by
  obtain ⟨hq,hd⟩ := core_momentum ha hS hx
  rw [dilate_derivative,backgroundEnergy,hq,hd,unitEnergy,energy,energy,dilate_vertical]
  simp only [dilate,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
  field_simp [ha.ne',(EHMaximum.Q_pos (by norm_num : (0:ℝ)<1) p).ne',(weight_pos p.1).ne']


def normalized (a S : ℝ) (z : C2 × C2) : ℝ :=
  backgroundEnergy a S (dilate a z.1) (dilate a z.2)/a^2

theorem normalized_germ {a S : ℝ} (ha : 0<a) (hS : 0<S) {z : C2 × C2}
    (hx : a^2*radiusSq z.1<S) :
    normalized a S =ᶠ[𝓝 z] (fun w => unitEnergy w.1 w.2) := by
  have ho : IsOpen {w : C2 × C2 | a^2*radiusSq w.1<S} :=
    isOpen_lt (continuous_const.mul (radiusSq_continuous.comp continuous_fst)) continuous_const
  filter_upwards [ho.mem_nhds hx] with w hw
  have he := core_energy ha hS hw w.2
  rw [dilate_derivative] at he
  rw [normalized,he]; field_simp [ha.ne']

theorem unitEnergy_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × C2 => unitEnergy z.1 z.2) := by
  have hq : ContDiff ℝ (⊤ : ℕ∞) (EHMaximum.Q 1) := by
    unfold EHMaximum.Q
    apply ContDiff.sqrt
    · unfold fibreSquare; fun_prop
    · intro x; linarith [fibreSquare_nonneg x]
  unfold unitEnergy energy
  apply ContDiff.add
  · exact ((hq.comp contDiff_fst).div ((weight_smooth.comp (contDiff_fst.comp contDiff_fst)).pow 2)
      (fun x => pow_ne_zero _ (weight_pos _).ne')).mul (normSq_smooth.comp (contDiff_fst.comp contDiff_snd))
  · apply ContDiff.mul
    · exact contDiff_const.div (contDiff_const.mul (hq.comp contDiff_fst)) (fun p => mul_ne_zero (by norm_num) (EHMaximum.Q_pos (by norm_num) p.1).ne')
    · apply normSq_smooth.comp
      have hr : ContDiff ℝ (⊤ : ℕ∞) ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      have hs : ContDiff ℝ (⊤ : ℕ∞) (star : ℂ → ℂ) := Complex.conjCLE.contDiff
      unfold vertical coefficient
      fun_prop

/-- The bound is chosen before a and S, at every finite jet order, including
when the chart point lies on the exceptional curve. -/
theorem core_jet_bound {K : Set (C2 × C2)} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ {a S : ℝ}, 0<a → 0<S → ∀ z∈K, a^2*radiusSq z.1<S →
      ‖iteratedFDeriv ℝ n (normalized a S) z‖≤C := by
  let f (z : C2 × C2) := unitEnergy z.1 z.2
  have hc : Continuous (iteratedFDeriv ℝ n f) := unitEnergy_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (n:ℕ∞)≤⊤))
  obtain ⟨C,hC⟩ := hK.bddAbove_image hc.norm.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun {a S} ha hS z hz hx => ?_⟩
  rw [((normalized_germ ha hS hx).iteratedFDeriv (𝕜:=ℝ) n).self_of_nhds]
  exact (hC (mem_image_of_mem _ hz)).trans (le_max_right _ _)

theorem unitEnergy_smul (p v : C2) (t : ℝ) : unitEnergy p (t • v)=t^2*unitEnergy p v := by
  have he : vertical p (t • v)=t • vertical p v := by
    simp only [vertical,Prod.smul_fst,Prod.smul_snd,Complex.real_smul]; ring
  simp only [unitEnergy,energy,he,Prod.smul_fst,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

set_option maxHeartbeats 600000 in
/-- Uniform ellipticity of the rescaled core, including at the exceptional
sphere, with both constants chosen on the fixed compact base patch. -/
theorem core_ellipticity {K : Set C2} (hK : IsCompact K) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ {a S : ℝ}, 0<a → 0<S → ∀ p∈K, a^2*radiusSq p<S → ∀ v : C2,
      c*‖v‖^2≤normalized a S (p,v) ∧ normalized a S (p,v)≤C*‖v‖^2 := by
  rcases K.eq_empty_or_nonempty with he|hne
  · subst K; exact ⟨1,1,by norm_num,by norm_num,fun _ _ _ hp => hp.elim⟩
  let B := K ×ˢ sphere (0:C2) 1
  let g (z : C2 × C2) := unitEnergy z.1 z.2
  have hc : IsCompact B := hK.prod (isCompact_sphere _ _)
  have hv₀ : ((1,0):C2)∈sphere (0:C2) 1 := by simp [Prod.norm_def]
  have hn : B.Nonempty := hne.prod ⟨_,hv₀⟩
  have pos {z : C2 × C2} (hz : z∈B) : 0<g z := by
    have hv : z.2≠0 := by intro e; have HH:=hz.2; simp [e] at HH
    exact energy_positive (EHMaximum.Q_pos (by norm_num) _) one_pos _ hv
  obtain ⟨lo,hlo,hmin⟩ := hc.exists_isMinOn hn unitEnergy_smooth.continuous.continuousOn
  obtain ⟨hi,hhi,hmax⟩ := hc.exists_isMaxOn hn unitEnergy_smooth.continuous.continuousOn
  refine ⟨g lo,g hi,pos hlo,pos hhi,fun {a S} ha hS p hp hx v => ?_⟩
  rw [(normalized_germ (z:=(p,v)) ha hS hx).self_of_nhds]
  by_cases hv : v=0
  · subst v; simp [unitEnergy,energy,vertical]
  · have hvp : 0<‖v‖ := norm_pos_iff.mpr hv
    let w := (‖v‖⁻¹:ℝ) • v
    have hw : w∈sphere (0:C2) 1 := by simp [w,norm_smul,hvp.ne']
    have he : v=‖v‖ • w := by simp [w,smul_smul,hvp.ne']
    have e : unitEnergy p v=‖v‖^2*unitEnergy p w := by conv_lhs => rw [he,unitEnergy_smul]
    change g lo*‖v‖^2≤unitEnergy p v ∧ unitEnergy p v≤g hi*‖v‖^2
    rw [e,mul_comm (‖v‖^2) (unitEnergy p w)]
    have Hmin : ∀ z∈B, g lo≤g z := isMinOn_iff.mp hmin
    have Hmax : ∀ z∈B, g z≤g hi := isMaxOn_iff.mp hmax
    have hlow := Hmin (p,w) ⟨hp,hw⟩
    have hhigh := Hmax (p,w) ⟨hp,hw⟩
    exact ⟨mul_le_mul_of_nonneg_right hlow (sq_nonneg _),mul_le_mul_of_nonneg_right hhigh (sq_nonneg _)⟩

theorem resolved_core_energy (P : BackgroundScale) (b : Tip) (side : Bool) (p v : C2)
    (hp : dilate P.a p ∈ (ChartIndex.cap b side).domain) (hx : P.a^2*radiusSq p<P.S) :
    let q : (ChartIndex.cap b side).domain := ⟨dilate P.a p,hp⟩
    let F := (ChartIndex.cap b side).atParam q
    P.energy _ (F.components.symm (dilate P.a v))=P.a^2*unitEnergy p v := by
  dsimp only
  rw [P.energy_in_frame ((ChartIndex.cap b side).atParam ⟨dilate P.a p,hp⟩) (Set.mem_univ _),
    ContinuousLinearEquiv.apply_symm_apply]
  change backgroundEnergy P.a P.S (dilate P.a p) (dilate P.a v)=_
  simpa only [dilate_derivative] using core_energy P.ha P.hS hx v

end Ricci5.Kummer.CapScale
