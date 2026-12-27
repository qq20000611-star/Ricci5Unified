import Ricci5.KummerOrbitInnerCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instResponseLawTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

abbrev SourceField := ModeSite → C2 → Fin 3 → Period

def chartView {E : Type} (F : Labels → ModeSite → C2 → E) (b : ModeSite)
    (z : Labels × C2) := F z.1 b z.2

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d : ℝ}
  {Y : Labels → ChartField} {R : Labels → SourceField}

structure ResponseLaw (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ)
    (Y : Labels → ChartField) (R : Labels → SourceField) : Prop where
  approx : ∀ u ∈ ball (0:Labels) (d/2), FieldApprox M (closedBall 0 d) (Y u)
  closed : ∀ b, CommonSite M (closedBall 0 d) b → ∀ u ∈ ball (0:Labels) (d/2), RowsClosed (Y u b)
  jets : ∀ b, CommonSite M (closedBall 0 d) b → SpatialJets (chartView Y b) (d/2)
  rhs : ∀ b, CommonSite M (closedBall 0 d) b → MixedJets (chartView R b) (d/2)
  eq : ∀ b, CommonSite M (closedBall 0 d) b → ∀ z ∈ spatialDomain (d/2),
    siteSymbol M A T z.1 b z.2 (chartView Y b z) = chartView R b z

def responseRhs (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (p u : Labels) : SourceField :=
  fun b x => tangentRhs ((b.background M A (u,x),solutionField T u b x),
    fderiv ℝ (b.background M A) (u,x) (p,0))

theorem MixedJets.prod {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Labels × C2 → E} {g : Labels × C2 → F}
    (h : MixedJets f d) (k : MixedJets g d) : MixedJets (fun z => (f z,g z)) d := by
  refine ⟨fun z hz => (h.diff z hz).prodMk (k.diff z hz),h.space.prod k.space,?_⟩
  intro v
  apply ((h.first v).prod (k.first v)).post (g:=id) (fun _ _ => contDiffAt_id)
  intro z hz
  exact DFunLike.congr_fun (((h.diff z hz).hasFDerivAt.prodMk (k.diff z hz).hasFDerivAt).fderiv) v

theorem VariationData.background_reg (a : VariationData M A T P (closedBall 0 d))
    (hd : 0 < d) (b : ModeSite) (z : Labels × C2) (hz : z ∈ spatialDomain (d/2)) :
    ContDiffAt ℝ ∞ (b.background M A) z :=
  (a.joint z.1 (closedBall_subset_closedBall (by linarith : d/2 ≤ d)
    (ball_subset_closedBall hz.1)) b.i b.o b.r b.t z.2).2

theorem VariationData.symbol_jets (a : VariationData M A T P (closedBall 0 d))
    (hd : 0 < d) (mix : MixedFamily M A T d) (b : ModeSite) (hb : CommonSite M (closedBall 0 d) b) :
    MixedJets (chartView (siteSymbol M A T) b) (d/2) := by
  have w := MixedJets.of_smooth (a.background_reg hd b)
  apply (w.prod (mix b hb).2.1).post (g:=fun q => coupledSymbol q.1 q.2)
    (fun _ _ => coupledSymbol_smooth.contDiffAt)
  exact fun _ _ => rfl

theorem VariationData.response (a : VariationData M A T P (closedBall 0 d))
    (hd : 0 < d) (ct : JointCOne M A T d) (tan : TangentSystem M A T d)
    (smooth : SpatiallySmoothFamily M A T d) (mix : MixedFamily M A T d) (p : Labels) :
    ResponseLaw M A T d (parameterField (solutionField T) p) (responseRhs M A T p) := by
  refine ⟨fun u hu => a.parameter_field hd ct hu p,?_,
    fun b hb => (mix b hb).2.1.first (p,0),?_,?_⟩
  · intro b hb u hu j x hx
    have sm (y) (hy : y ∈ modeBall) := contDiffAt_pi.mp
      (((smooth b hb u hu).1.first (p,0)).contDiffAt (isOpen_ball.mem_nhds hy)) j
    refine ⟨sm x hx,?_,fderiv_const_apply _⟩
    obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
    have hk := isCompact_closedBall x r
    exact (((tan b hb).2 u hu p _ hk sub j).1.2.classical hk
      (fun y hy => (sm y (sub hy)).of_le (by simp))
      (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hr))).2
  · intro b hb
    have w := MixedJets.of_smooth (a.background_reg hd b)
    have v : MixedJets (fun z => fderiv ℝ (b.background M A) z (p,0)) (d/2) :=
      MixedJets.of_smooth fun z hz =>
        ((a.background_reg hd b z hz).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    apply ((w.prod (mix b hb).2.1).prod v).post (g:=tangentRhs) (fun _ _ => tangentRhs_smooth.contDiffAt)
    exact fun _ _ => rfl
  · exact fun b hb z hz => tangentRhs_eq (((tan b hb).1 z hz (p,0)).1)


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SpatialJets.continuous {f : Labels × C2 → E} (h : SpatialJets f d) :
    ContinuousOn f (spatialDomain d) := by
  have t := (continuousMultilinearCurryFin0 ℝ C2 E).continuous.comp_continuousOn (h.ct 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using t

theorem MixedJets.cOne {f : Labels × C2 → E} (h : MixedJets f d) :
    ContDiffOn ℝ 1 f (spatialDomain d) := by
  rw [show (1:WithTop ℕ∞) = 0+1 from (zero_add _).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen (spatialDomain_open d),contDiffOn_zero]
  refine ⟨fun z hz => (h.diff z hz).differentiableWithinAt,by simp,?_⟩
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_clm_apply.mpr
  intro p
  exact (h.first p).continuous.continuousAt ((spatialDomain_open d).mem_nhds hz)

theorem MixedJets.site_lip {f : Labels × C2 → E} (h : MixedJets f d)
    {a r : ℝ} (ha : a < d) (hr : r < 1/2) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ closedBall (0:Labels) a, ∀ v ∈ closedBall (0:Labels) a,
      ∀ x ∈ closedBall (0:C2) r, ‖f (v,x) - f (u,x)‖ ≤ L * ‖v-u‖ := by
  let K := closedBall (0:Labels) a ×ˢ closedBall (0:C2) r
  have sub : K ⊆ spatialDomain d := prod_mono (closedBall_subset_ball ha) (closedBall_subset_ball hr)
  have cp := (isCompact_closedBall (0:Labels) a).prod (isCompact_closedBall (0:C2) r)
  have ct : ContinuousOn (fderiv ℝ f) K := fun z hz =>
    ((h.cOne.contDiffAt ((spatialDomain_open d).mem_nhds (sub hz))).fderiv_right
      (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨L,bd⟩ := cp.exists_bound_of_continuousOn (f:=fderiv ℝ f) ct
  refine ⟨max 0 L,le_max_left _ _,?_⟩
  intro u hu v hv x hx
  have le := ((convex_closedBall (0:Labels) a).prod (convex_closedBall (0:C2) r)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=f) (C:=L) (fun z hz => h.diff z (sub hz)) bd
    (show (u,x) ∈ K from ⟨hu,hx⟩) (show (v,x) ∈ K from ⟨hv,hx⟩)
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_left (norm_nonneg _)] at le
  exact le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Ricci5.Kummer.Forms.IndependentMarking
