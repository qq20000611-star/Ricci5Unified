import Ricci5.KummerRealWeight
import Ricci5.KummerCapWeightLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Maximal weighted length on the actual compact Kummer resolution, and
normalization of genuine one-forms at an attained maximum. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine

def ContinuousInCharts (u : OneForm) : Prop :=
  ∀ i : ChartIndex, Continuous (fun p : i.domain => representative u i p.val)

theorem coefficient_continuous : Continuous coefficient := by
  unfold coefficient
  exact (continuous_const.mul continuous_snd).mul (Complex.continuous_conj.comp continuous_fst)

theorem cap_dual_cont {Q D : C2 → ℝ} (hq : Continuous Q) (hd : Continuous D)
    (qp : ∀ p,0<Q p) (dp : ∀ p,0<D p) :
    Continuous (fun z : C2 × C2 => capDual (Q z.1) (D z.1) z.1 z.2) := by
  have weight : Continuous CapMetric.weight := weight_smooth.continuous
  have co := coefficient_continuous
  have hw (s : ℂ) : (CapMetric.weight s:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (weight_pos s).ne'
  simp only [capDual,diagonal,HodgeOverlap.toCoframe,inv_div]
  fun_prop (disch := intro z; first | exact hw _ | exact (qp _).ne' | exact (dp _).ne')

theorem affine_energy_continuous :
    Continuous (fun z : C2 × C2 => HodgeOverlap.affineDualSquare 1 z.1 z.2) := by
  simp_rw [←unit_dual]
  apply cap_dual_cont _ continuous_const (EHMaximum.Q_pos one_pos) (fun _ => one_pos)
  exact Real.continuous_sqrt.comp (continuous_const.add EHMaximum.fibreSquare_smooth.continuous)

theorem chart_dual_continuous (P : BackgroundScale) (i : ChartIndex) :
    Continuous (fun z : C2 × C2 => chartDual P i z.1 z.2) := by
  cases i with
  | window => exact ((normSq_smooth.continuous.comp continuous_fst).add
      (normSq_smooth.continuous.comp continuous_snd)).comp continuous_snd
  | cap =>
    exact cap_dual_cont (capQ_smooth P.ha P.hS).continuous (capD_smooth P.a P.hS).continuous
      (capQ_pos P.ha P.hS) (capD_pos P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small)

theorem dual_section_continuous (P : BackgroundScale) {u : OneForm} (hu : ContinuousInCharts u) :
    Continuous (fun y => dualSquare P y (u y)) := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨⟨i,p,e⟩,hf⟩:=P.has_adapted_frame y
  subst y
  apply i.param_embedding.continuousAt_iff.mp
  have eqn : (fun z : i.domain => dualSquare P (i.param z) (u _)) =ᶠ[𝓝 p]
      (fun z => chartDual P i z.val (representative u i z.val)) := by
    filter_upwards [((i.active_open P.S).preimage i.param_embedding.continuous).mem_nhds hf] with q hq
    rw [representative_at]
    exact dual_in_frame P (i.atParam q) hq (u _)
  exact ((chart_dual_continuous P i).comp (continuous_subtype_val.prodMk (hu i))).continuousAt.congr_of_eventuallyEq eqn

theorem mass_continuous (P : BackgroundScale) (δ : ℝ) {u : OneForm} (hu : ContinuousInCharts u) :
    Continuous (mass P δ u) :=
  (dual_section_continuous P hu).div ((fourth_continuous P.a).rpow_const (fun y => Or.inl (fourth_pos P.ha y).ne'))
    (fun y => (Real.rpow_pos_of_pos (fourth_pos P.ha y) _).ne')

theorem representative_smul (c : ℝ) (u : OneForm) (i : ChartIndex) (z : C2) :
    representative (c • u) i z=c • representative u i z := by
  classical
  by_cases hz : z∈i.domain
  · simp [representative,hz,chartCoeffs,coefficients]
  · simp [representative,hz]

theorem ContinuousInCharts.smul {u : OneForm} (hu : ContinuousInCharts u) (c : ℝ) :
    ContinuousInCharts (c • u) := by
  intro i
  simp only [representative_smul]
  exact (continuous_const_smul (T:=C2) c).comp (hu i)

theorem mass_smul (P : BackgroundScale) (δ c : ℝ) (u : OneForm) (y : Resolved) :
    mass P δ (c • u) y=c^2*mass P δ u y := by
  let F:=P.frame y
  have scale (i : ChartIndex) (p w : C2) : chartDual P i p (c • w)=c^2*chartDual P i p w := by
    cases i
    · exact Annular.flatNorm_scale c w
    · exact capDual_smul _ _ _ _ _
  have hd (v : OneForm) : dualSquare P y (v y)=chartDual P F.index F.parameter (representative v F.index F.parameter) := by
    rw [representative_frame v F]; exact dual_in_frame P F (P.frame_active y) _
  rw [mass,mass,hd,hd,representative_smul,scale,mul_div_assoc]

theorem mass_maximum (P : BackgroundScale) (δ : ℝ) {u : OneForm} (hu : ContinuousInCharts u) :
    ∃ y : Resolved, Bounded P δ (mass P δ u y) u := by
  have ne : (univ : Set Resolved).Nonempty := ⟨bolt 0 Hopf.north,mem_univ _⟩
  obtain ⟨y,_,hy⟩:=isCompact_univ.exists_isMaxOn ne (mass_continuous P δ hu).continuousOn
  exact ⟨y,fun z => (isMaxOn_iff.mp hy) z (mem_univ _)⟩

/-- The global upper bound and its marked value are both exactly one.
No maximizing sequence or continuity at a fictitious chart boundary is used. -/
theorem normalize_maximum (P : BackgroundScale) (δ : ℝ) {u : OneForm}
    (hu : ContinuousInCharts u) (hn : u≠0) :
    ∃ (c : ℝ) (y : Resolved), 0<c ∧ Bounded P δ 1 (c • u) ∧ mass P δ (c • u) y=1 := by
  obtain ⟨y,hy⟩:=mass_maximum P δ hu
  let m:=mass P δ u y
  have hp : 0<m := by
    by_contra! hm
    exact hn ((bounded_zero_iff P δ u).mp (fun z => (hy z).trans hm))
  have hroot:=Real.sqrt_pos.mpr hp
  have scal : (Real.sqrt m)⁻¹^2*m=1 := by rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  refine ⟨(Real.sqrt m)⁻¹,y,inv_pos.mpr hroot,fun z => ?_,?_⟩
  · rw [mass_smul,←scal]; exact mul_le_mul_of_nonneg_left (hy z) (sq_nonneg _)
  · rw [mass_smul]; exact scal

end Ricci5.Kummer.FibreWeight
