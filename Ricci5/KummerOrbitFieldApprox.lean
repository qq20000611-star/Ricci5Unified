import Ricci5.KummerOrbitMixedFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 130000
local instance instFieldApproxTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

abbrev ChartField := ModeSite → C2 → ChartTriple

def CommonSite (M : Labels → IndependentMarking) (S : Set Labels) (b : ModeSite) : Prop :=
  ∀ u ∈ S, b.active (M u)

def FieldApprox (M : Labels → IndependentMarking) (S : Set Labels) (Y : ChartField) : Prop :=
  ∀ u ∈ S, ∀ s : Finset ModeSite, (∀ b ∈ s, CommonSite M S b) →
    ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ ε : ℝ, 0 < ε → ∃ v : OrbitSeq, RowBounded (M u) v ∧
      ∀ b ∈ s, ContinuousOn (b.correction v) modeBall ∧
        ∀ x ∈ closedBall (0:C2) r, ‖b.correction v x - Y b x‖ ≤ ε

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels}
  {Y Z : ChartField} {u : Labels}

def solutionField (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (u : Labels) : ChartField := fun b => b.correction (correctionOrbit T u)

theorem VariationData.field (a : VariationData M A T P S) (hu : u ∈ S) :
    FieldApprox M S (solutionField T u) := by
  intro w hw s _ r _ ε ep
  refine ⟨_,a.row w hw u hu,?_⟩
  intro b _
  refine ⟨(a.cv b).comp (f:=fun x => (u,x)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨hu,hx⟩),?_⟩
  intro x _
  simpa [solutionField] using ep.le

theorem FieldApprox.diff (h : FieldApprox M S Y) (k : FieldApprox M S Z) (c d : ℝ) :
    FieldApprox M S (fun b x => c • Y b x - d • Z b x) := by
  intro u hu s hs r hr ε ep
  let D := 1+‖c‖+‖d‖
  have dp : 0 < D := by unfold D; positivity
  obtain ⟨v,hv,p⟩ := h u hu s hs r hr (ε/D) (by positivity)
  obtain ⟨w,hw,q⟩ := k u hu s hs r hr (ε/D) (by positivity)
  refine ⟨_,hv.diff hw c d,?_⟩
  intro b hb
  have eq (x) (hx : x ∈ modeBall) := b.correction_diff hv.frames hw.frames c d hx
  refine ⟨(((p b hb).1.const_smul c).sub ((q b hb).1.const_smul d)).congr eq,?_⟩
  intro x hx
  rw [eq x (closedBall_subset_ball hr.2 hx),sub_sub_sub_comm,←smul_sub,←smul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_left ((p b hb).2 x hx) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ((q b hb).2 x hx) (norm_nonneg _))).trans ?_
  rw [←add_mul]
  exact (mul_le_mul_of_nonneg_right (show ‖c‖+‖d‖ ≤ D by unfold D;linarith)
    (by positivity : 0 ≤ ε/D)).trans_eq (mul_div_cancel₀ ε dp.ne')

theorem FieldApprox.limit {ι : Type} {l : Filter ι} [l.NeBot] {F : ι → ChartField}
    (h : ∀ᶠ i in l, FieldApprox M S (F i))
    (lim : ∀ b, CommonSite M S b → ∀ r ∈ Ioo (0:ℝ) (1/2),
      TendstoUniformlyOn (fun i => F i b) (Y b) l (closedBall 0 r)) :
    FieldApprox M S Y := by
  intro u hu s hs r hr ε ep
  have ev : ∀ᶠ i in l, ∀ b ∈ s, ∀ x ∈ closedBall (0:C2) r, dist (Y b x) (F i b x) < ε/2 :=
    (eventually_all_finset s).mpr fun b hb =>
      Metric.tendstoUniformlyOn_iff.mp (lim b (hs b hb) r hr) _ (half_pos ep)
  obtain ⟨i,hi,near⟩ := (h.and ev).exists
  obtain ⟨v,hv,bd⟩ := hi u hu s hs r hr _ (half_pos ep)
  refine ⟨v,hv,fun b hb => ⟨(bd b hb).1,?_⟩⟩
  intro x hx
  rw [←dist_eq_norm]
  have a := (bd b hb).2 x hx
  rw [←dist_eq_norm] at a
  have t := near b hb x hx
  rw [dist_comm] at t
  exact (dist_triangle _ (F i b x) _).trans ((add_le_add a t.le).trans_eq (add_halves ε))


theorem site_slope_uniform {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Labels × C2 → E} {U : Set Labels} (hu : U ∈ 𝓝 u)
    {K : Set C2} (hk : IsCompact K) (h : ∀ z ∈ U ×ˢ K, ContDiffAt ℝ 1 F z) (p : Labels) :
    TendstoUniformlyOn (fun t : ℝ => fun x => t⁻¹ • (F (u+t • p,x) - F (u,x)))
      (fun x => fderiv ℝ F (u,x) (p,0)) (𝓝[≠] 0) K := by
  obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let B := closedBall u r
  have m : u ∈ B := mem_closedBall_self rp.le
  have ct : ContinuousOn (fderiv ℝ F) (B ×ˢ K) :=
    fun z hz => ((h z ⟨sub hz.1,hz.2⟩).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  let D := ε/(1+‖p‖)
  have dp : 0 < D := by unfold D;positivity
  obtain ⟨δ,lt,bd⟩ := Metric.uniformContinuousOn_iff.mp
    (((isCompact_closedBall u r).prod hk).uniformContinuousOn_of_continuous ct) D dp
  have t : Tendsto (fun t : ℝ => u+t • p) (𝓝[≠] 0) (𝓝 u) := by
    simpa using (tendsto_const_nhds (x:=u)).add
      ((tendsto_id.mono_right (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ) (a:=0))).smul_const p)
  let R := min r (δ/2)
  have rp' : 0 < R := lt_min rp (half_pos lt)
  filter_upwards [t.eventually (closedBall_mem_nhds _ rp'), self_mem_nhdsWithin] with t ht tn
  intro x hx
  have inc : closedBall u R ⊆ B := closedBall_subset_closedBall (min_le_left _ _)
  have cv := (convex_closedBall u R).prod (convex_singleton x)
  have a := cv.norm_image_sub_le_of_norm_fderiv_le' (𝕜:=ℝ) (f:=F)
    (φ:=fderiv ℝ F (u,x)) (C:=D)
    (fun z hz => (h z ⟨sub (inc hz.1),singleton_subset_iff.mpr hx hz.2⟩).differentiableAt one_ne_zero)
    (by
      rintro ⟨y,z⟩ ⟨hy,hz⟩
      change z = x at hz
      subst z
      rw [←dist_eq_norm]
      apply le_of_lt
      apply bd (y,x) ⟨inc hy,hx⟩ (u,x) ⟨m,hx⟩
      rw [Prod.dist_eq,dist_self]
      exact max_lt ((mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self lt))) lt)
    (show (u,x) ∈ closedBall u R ×ˢ ({x} : Set C2) from ⟨mem_closedBall_self rp'.le,rfl⟩)
    (show (u+t • p,x) ∈ closedBall u R ×ˢ ({x} : Set C2) from ⟨ht,rfl⟩)
  have nz : t ≠ 0 := tn
  have e : (u+t • p,x)-(u,x) = t • (p,(0:C2)) := by simp [Prod.mk_sub_mk,Prod.smul_mk]
  rw [e,map_smul,norm_smul,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at a
  rw [dist_comm,dist_eq_norm]
  change ‖t⁻¹ • (F (u+t • p,x) - F (u,x)) - fderiv ℝ F (u,x) (p,0)‖ < ε
  rw [←inv_smul_smul₀ nz (fderiv ℝ F (u,x) (p,0)),←smul_sub,norm_smul,norm_inv,
    inv_mul_lt_iff₀ (norm_pos_iff.mpr nz)]
  refine a.trans_lt ?_
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr nz)
  exact (mul_lt_mul_of_pos_left (by linarith : ‖p‖ < 1+‖p‖) dp).trans_eq
    (div_mul_cancel₀ _ (by positivity))


def parameterField (F : Labels → ChartField) (p : Labels) (u : Labels) : ChartField :=
  fun b x => fderiv ℝ (fun z : Labels × C2 => F z.1 b z.2) (u,x) (p,0)

theorem FieldApprox.parameter {F : Labels → ChartField} {U : Set Labels} (hu : U ∈ 𝓝 u)
    (h : ∀ v ∈ U, FieldApprox M S (F v))
    (sm : ∀ b, CommonSite M S b → ∀ z ∈ U ×ˢ modeBall,
      ContDiffAt ℝ 1 (fun a : Labels × C2 => F a.1 b a.2) z) (p : Labels) :
    FieldApprox M S (parameterField F p u) := by
  let G := fun t : ℝ => fun b x => t⁻¹ • (F (u+t • p) b x - F u b x)
  apply FieldApprox.limit (l:=𝓝[≠] (0:ℝ)) (F:=G)
  · have t : Tendsto (fun t : ℝ => u+t • p) (𝓝[≠] 0) (𝓝 u) := by
      simpa using (tendsto_const_nhds (x:=u)).add
        ((tendsto_id.mono_right (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ) (a:=0))).smul_const p)
    filter_upwards [t.eventually hu] with t ht
    simpa only [G,smul_sub] using (h _ ht).diff (h u (mem_of_mem_nhds hu)) t⁻¹ t⁻¹
  · intro b hb r hr
    exact site_slope_uniform (F:=fun a : Labels × C2 => F a.1 b a.2) hu (isCompact_closedBall _ _)
      (fun z hz => sm b hb z ⟨hz.1,closedBall_subset_ball hr.2 hz.2⟩) p

theorem VariationData.parameter_field {d : ℝ}
    (a : VariationData M A T P (closedBall 0 d)) (hd : 0 < d)
    (ct : JointCOne M A T d) (hu : u ∈ ball (0:Labels) (d/2)) (p : Labels) :
    FieldApprox M (closedBall 0 d) (parameterField (solutionField T) p u) := by
  apply FieldApprox.parameter (isOpen_ball.mem_nhds hu)
  · exact fun v hv => a.field (closedBall_subset_closedBall (by linarith : d/2 ≤ d)
      (ball_subset_closedBall hv))
  · exact fun b hb z hz => (ct b hb).1.contDiffAt ((spatialDomain_open _).mem_nhds hz)

end Ricci5.Kummer.Forms.IndependentMarking
