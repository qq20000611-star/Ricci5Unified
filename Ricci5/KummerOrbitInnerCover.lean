import Ricci5.KummerOrbitFieldApprox

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 120000
local instance instInnerCoverTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels}
  {u : Labels}

structure InnerCover (M : Labels → IndependentMarking) (S : Set Labels) where
  sites : Finset ModeSite
  active : ∀ b ∈ sites, CommonSite M S b
  radius : ℝ
  valid : radius ∈ Ioo (0:ℝ) (1/2)
  site : Resolved → ModeSite
  used : ∀ y, site y ∈ sites
  reg : ∀ y, y ∈ (site y).region
  inside : ∀ y, (site y).coord y ∈ closedBall (0:C2) radius

theorem VariationData.inner_cover (a : VariationData M A T P S) : Nonempty (InnerCover M S) := by
  classical
  choose f hf act using a.sites
  let r := fun y => (dist ((f y).coord y) 0 + 1/2)/2
  have d (y) : dist ((f y).coord y) 0 < r y ∧ r y < 1/2 := by
    have l : dist ((f y).coord y) 0 < 1/2 := (hf y).2
    unfold r
    constructor <;> linarith
  let U := fun y => (f y).i.chart.source ∩ (f y).coord ⁻¹' ball 0 (r y)
  have op (y) : IsOpen (U y) := (f y).i.chart.isOpen_inter_preimage
    (isOpen_ball.preimage (f y).back_continuous)
  have cov : (univ : Set Resolved) ⊆ ⋃ y, U y := fun y _ =>
    mem_iUnion.mpr ⟨y,(hf y).1,(d y).1⟩
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U op cov
  choose g hg mem using fun y => mem_iUnion₂.mp (sub (mem_univ y))
  have h : ∀ᶠ R in 𝓝[<] ((1:ℝ)/2), ∀ y ∈ s, r y < R :=
    (eventually_all_finset s).mpr fun y _ => eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (d y).2)
  obtain ⟨R,lt,rp,hi⟩ := ((show ∀ᶠ R in 𝓝[<] ((1:ℝ)/2), R < 1/2 from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and h)).exists
  refine ⟨s.image f,?_,R,⟨rp,lt⟩,f ∘ g,fun y => Finset.mem_image_of_mem f (hg y),?_,?_⟩
  · intro b hb
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact act y
  · exact fun y => ⟨(mem y).1,ball_subset_ball (d (g y)).2.le (mem y).2⟩
  · exact fun y => ball_subset_closedBall (ball_subset_ball (hi _ (hg y)).le (mem y).2)

def siteSymbol (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (u : Labels)
    (b : ModeSite) (x : C2) : CoupledRows :=
  coupledSymbol (b.background M A (u,x)) (solutionField T u b x)

def InnerCover.sourceBound (c : InnerCover M S) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (u : Labels)
    (Y : ChartField) (D : ℝ) : Prop :=
  ∀ b ∈ c.sites, ∀ x ∈ closedBall (0:C2) c.radius, ‖siteSymbol M A T u b x (Y b x)‖ ≤ D


theorem VariationData.symbol_bound (a : VariationData M A T P S) (c : InnerCover M S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ S, ∀ b ∈ c.sites, ∀ x ∈ closedBall (0:C2) c.radius,
      ‖siteSymbol M A T u b x‖ ≤ C := by
  let K := closedBall (0:C2) c.radius
  have sub : K ⊆ modeBall := closedBall_subset_ball c.valid.2
  have cp := a.bal.compact.prod (isCompact_closedBall (0:C2) c.radius)
  have ct (b : ModeSite) : ContinuousOn (fun z : Labels × C2 => siteSymbol M A T z.1 b z.2)
      (S ×ˢ K) := by
    have w : ContinuousOn (b.background M A) (S ×ˢ K) :=
      fun z hz => (a.joint _ hz.1 b.i b.o b.r b.t z.2).2.continuousAt.continuousWithinAt
    have q := w.prodMk ((a.cv b).mono (prod_mono (Subset.refl _) sub))
    have t := coupledSymbol_smooth.continuous.comp_continuousOn q
    exact t
  choose D bd using fun b => cp.exists_bound_of_continuousOn (f:=fun z : Labels × C2 => siteSymbol M A T z.1 b z.2) (ct b)
  obtain ⟨C,hc⟩ := (c.sites.finite_toSet.image D).bddAbove
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro u hu b hb x hx
  exact (bd b (u,x) ⟨hu,hx⟩).trans ((hc (mem_image_of_mem _ hb)).trans (le_max_right _ _))

theorem VariationData.read_coercive (a : VariationData M A T P S) (c : InnerCover M S)
    (b : ModeSite) (act : CommonSite M S b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ S, ∀ (v : OrbitSeq), RowBounded (M u) v →
      ContinuousOn (b.correction v) modeBall → ∀ D : ℝ,
      c.sourceBound A T u (fun t => t.correction v) D →
      ∀ r ∈ Ioo (0:ℝ) (1/2), (∫ x in closedBall (0:C2) r, ‖b.correction v x‖^2 ∂windowHaar) ≤ C*D^2 := by
  obtain ⟨L,lp,bd⟩ := a.bal.site_variation b act
  have bp := b.massFactor_pos
  refine ⟨b.massFactor⁻¹*(L*((2304/7)*flatMeasure.real univ)),by positivity,?_⟩
  intro u hu v hv ct D src r hr
  obtain ⟨_,_,_,_,_,_,_,real,det,hn,kp,small,pt⟩ := a.sol u hu
  have bound (y : Resolved) (j : Fin 3) :
      ‖(c.site y).linearRow (M u) (A u) (correctionOrbit T u) v ((c.site y).coord y) j‖^2 ≤ D^2 := by
    have h := src _ (c.used y) _ (c.inside y)
    have t := (norm_le_pi_norm _ j).trans h
    unfold siteSymbol at t
    rw [coupledSymbol_apply] at t
    exact pow_le_pow_left₀ (norm_nonneg _) t _
  have le := pt.chart_coercive real det hn kp small hv (b:=c.site)
    (fun y => ⟨c.reg y,c.active _ (c.used y) u hu⟩) (integrable_const (D^2)) bound
  rw [integral_const,smul_eq_mul] at le
  have hi := (hv.integral real det).2.1
  have m := bd u hu v hv.frames
  obtain ⟨X,hx⟩ := b.exists_read ct hi m
  have w := b.reads_bound hx hi (hv.nonneg real) lp m
  have t := b.spatial_mass (f:=b.correction v) hx ct (isCompact_closedBall _ _)
    (closedBall_subset_ball hr.2)
  rw [mul_assoc b.massFactor⁻¹,le_inv_mul_iff₀ bp]
  exact (t.trans w).trans ((mul_le_mul_of_nonneg_left le lp).trans_eq (by ring))


theorem VariationData.field_coercive (a : VariationData M A T P S) (c : InnerCover M S)
    (b : ModeSite) (act : CommonSite M S b) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ S, ∀ Y : ChartField, FieldApprox M S Y →
      ContinuousOn (Y b) modeBall → ∀ D : ℝ, 0 < D → c.sourceBound A T u Y D →
      (∫ x in closedBall (0:C2) r, ‖Y b x‖^2 ∂windowHaar) ≤ C*D^2 := by
  classical
  obtain ⟨L,lp,hL⟩ := a.symbol_bound c
  obtain ⟨H,hp,hH⟩ := a.read_coercive c b act
  let K := closedBall (0:C2) r
  have hk : IsCompact K := isCompact_closedBall _ _
  have sub : K ⊆ modeBall := closedBall_subset_ball hr.2
  refine ⟨2*windowHaar.real K + 2*H*(L+1)^2,by positivity,?_⟩
  intro u hu Y hy ct D dp src
  have hs : ∀ t ∈ insert b c.sites, CommonSite M S t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with e|e
    · exact e.symm ▸ act
    · exact c.active _ e
  obtain ⟨v,hv,approx⟩ := hy u hu _ hs (max r c.radius)
    ⟨hr.1.trans_le (le_max_left _ _),max_lt hr.2 c.valid.2⟩ D dp
  have bd : c.sourceBound A T u (fun t => t.correction v) ((L+1)*D) := by
    intro t ht x hx
    have small := (approx t (Finset.mem_insert_of_mem ht)).2 x
      (closedBall_subset_closedBall (le_max_right _ _) hx)
    let Q := siteSymbol M A T u t x
    have e : Q (t.correction v x) = Q (t.correction v x - Y t x) + Q (Y t x) := by
      rw [map_sub,sub_add_cancel]
    change ‖Q (t.correction v x)‖ ≤ _
    rw [e,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add ((Q.le_opNorm _).trans
      (mul_le_mul (hL u hu t ht x hx) small (norm_nonneg _) lp)) (src t ht x hx))
  obtain ⟨cv,err⟩ := approx b (Finset.mem_insert_self _ _)
  have le := hH u hu v hv cv _ bd r hr
  have vi : IntegrableOn (fun x => ‖b.correction v x‖^2) K windowHaar := ((cv.mono sub).norm.pow 2).integrableOn_compact hk (μ:=windowHaar)
  have yi := ((ct.mono sub).norm.pow 2).integrableOn_compact hk (μ:=windowHaar)
  have ci : IntegrableOn (fun _ => 2*D^2) K windowHaar := integrableOn_const hk.measure_lt_top.ne
  have step : (∫ x in K, ‖Y b x‖^2 ∂windowHaar) ≤
      ∫ x in K, 2*D^2 + 2*‖b.correction v x‖^2 ∂windowHaar := by
    apply setIntegral_mono_on yi (ci.add (vi.const_mul 2)) hk.measurableSet
    intro x hx
    have e := err x (closedBall_subset_closedBall (le_max_left _ _) hx)
    have h := (norm_le_norm_sub_add (Y b x) (b.correction v x))
    rw [norm_sub_rev] at h
    have f := pow_le_pow_left₀ (norm_nonneg _) (h.trans (add_le_add_left e _)) 2
    change ‖Y b x‖^2 ≤ 2*D^2 + 2*‖b.correction v x‖^2
    nlinarith only [f,sq_nonneg (D-‖b.correction v x‖)]
  rw [integral_add ci (vi.const_mul 2),setIntegral_const,smul_eq_mul,integral_const_mul] at step
  exact step.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left le
    (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring))

end Ricci5.Kummer.Forms.IndependentMarking
