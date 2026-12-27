import Ricci5.KummerOrbitParameterRows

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


set_option synthInstance.maxSize 65536
open Metric


open scoped Matrix.Norms.Operator

structure BalanceFamily (M : Labels → IndependentMarking) (A : Labels → Mat)
    (P : BackgroundScale) (S : Set Labels) : Prop where
  atlas : ∀ u, (M u).atlas = P
  compact : IsCompact S
  convex : Convex ℝ S
  frames : ∀ u ∈ S, ∀ b, FrameSmoothAt (fun t => (M t).tip b) u
  matrix : ∀ u ∈ S, ContDiffAt ℝ ∞ A u
  data : ∀ u ∈ S, ∃ p s, (M u).Realizes p s ∧ (M u).densityClose ∧ A u * intersection p * (A u)ᵀ = 1

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {S : Set Labels}

theorem parameter_lip_compact {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set C2} (cp : IsCompact (S ×ˢ K)) (cv : Convex ℝ S)
    {f : Labels × C2 → V} (sm : ∀ z ∈ S ×ˢ K, ContDiffAt ℝ ∞ f z) :
    ∃ B : ℝ, ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ K, ‖f (u,x)-f (v,x)‖ ≤ B * ‖u-v‖ := by
  have ct : ContinuousOn (fun z => ‖fderiv ℝ f z‖) (S ×ˢ K) := fun z hz =>
    ((sm z hz).fderiv_right (m:=1) (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨B,bd⟩ := cp.bddAbove_image ct
  refine ⟨B,?_⟩
  intro u hu v hv x hx
  have sub : S ×ˢ {x} ⊆ S ×ˢ K := Set.prod_mono Subset.rfl (singleton_subset_iff.mpr hx)
  have e := (cv.prod (convex_singleton x)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=f) (fun z hz => (sm z (sub hz)).differentiableAt (by simp))
    (fun z hz => bd (mem_image_of_mem _ (sub hz)))
    (show (v,x) ∈ S ×ˢ {x} from ⟨hv,rfl⟩) (show (u,x) ∈ S ×ˢ {x} from ⟨hu,rfl⟩)
  simpa [Prod.norm_def] using e

theorem BalanceFamily.patch (h : BalanceFamily M A P S) (i : ChartIndex)
    {K : Set C2} (hk : IsCompact K) :
    ∃ L : ℝ, 0 < L ∧ ∀ u ∈ S, ∀ x ∈ K,
      (∀ v ∈ S, ‖(M u).balanceCoefficients (A u) i x -
        (M v).balanceCoefficients (A v) i x‖ ≤ L * ‖u-v‖) ∧
      ∀ {y : Resolved} (F : SurfaceFrame y), F.index = i → F.parameter.val = x →
        y ∈ F.index.active P.S → ∀ a, SmoothCovector a →
        ‖exactTest a i x‖^2 ≤ L * (M u).exactEnergy a y := by
  let f := fun z : Labels × C2 => (M z.1).balanceCoefficients (A z.1) i z.2
  have cp := h.compact.prod hk
  have sm (z) (hz : z ∈ S ×ˢ K) : ContDiffAt ℝ ∞ f z :=
    balance_coefficients_smooth (h.frames z.1 hz.1) (h.matrix z.1 hz.1) i z.2
  obtain ⟨B,bd⟩ := parameter_lip_compact cp h.convex sm
  have : CompactSpace ↥(S ×ˢ K) := isCompact_iff_compactSpace.mp cp
  let g := fun z : ↥(S ×ˢ K) => (M z.val.1).localRows i z.val.2
  have cg : Continuous g := continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn (fun z => (f z).1) (S ×ˢ K) from
      fun z hz => (sm z hz).continuousAt.fst.continuousWithinAt)
  obtain ⟨ε,C,ep,cp',symb⟩ := uniform_local_symbol g (fun _ => 0) cg continuous_const
    (fun z => (M _).localRows_kernel i _)
  let D := (C + Complex.normSq i.areaCoefficient)/ε
  have dp : 0 < D := div_pos (add_pos_of_pos_of_nonneg cp' (Complex.normSq_nonneg _)) ep
  refine ⟨max B D,dp.trans_le (le_max_right _ _),?_⟩
  intro u hu x hx
  obtain ⟨p,s,real,det,_⟩ := h.data u hu
  constructor
  · intro v hv
    have e := bd u hu v hv x hx
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro y F hi ex act a ha
    subst i x
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right B D)
      ((M u).exactEnergy_nonneg real a y))
    unfold D
    rw [div_mul_eq_mul_div,le_div_iff₀' ep]
    apply (M u).exact_energy_chart real det F (by rw [h.atlas];exact act) ha cp'
    intro X
    simpa [localCost,g] using symb ⟨(u,F.parameter.val),hu,hx⟩ X 0


def UniformPatch (M : Labels → IndependentMarking) (A : Labels → Mat)
    (P : BackgroundScale) (S : Set Labels) (L : ℝ) : Prop :=
  ∀ y : Resolved, ∃ F : SurfaceFrame y, y ∈ F.index.active P.S ∧
    ∀ u ∈ S, (∀ v ∈ S, ‖(M u).balanceCoefficients (A u) F.index F.parameter.val -
      (M v).balanceCoefficients (A v) F.index F.parameter.val‖ ≤ L * ‖u-v‖) ∧
      ∀ a, SmoothCovector a → ‖exactTest a F.index F.parameter.val‖^2 ≤
        L * (M u).exactEnergy a y

theorem BalanceFamily.uniform_patch (h : BalanceFamily M A P S) :
    ∃ L : ℝ, 0 < L ∧ UniformPatch M A P S L := by
  let F := P.frame
  let U := fun y => ((F y).chart.source ∩ (F y).chart ⁻¹' ball (F y).parameter.val 1) ∩
    (F y).index.active P.S
  have op (y) : IsOpen (U y) :=
    ((F y).chart.isOpen_inter_preimage isOpen_ball).inter ((F y).index.active_open _)
  have cov : (univ : Set Resolved) ⊆ ⋃ y, U y := by
    intro y _
    refine mem_iUnion.mpr ⟨y,⟨(F y).in_source,?_⟩,P.frame_active y⟩
    exact mem_ball.mpr (by rw [(F y).value,dist_self];norm_num)
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U op cov
  choose L lp patch using fun y => h.patch (F y).index (isCompact_closedBall (F y).parameter.val 1)
  let D := 1 + ∑ y ∈ s, L y
  have nn := Finset.sum_nonneg (s:=s) (fun y _ => (lp y).le)
  refine ⟨D,add_pos_of_pos_of_nonneg one_pos nn,?_⟩
  intro y
  obtain ⟨w,hw,hy⟩ := mem_iUnion₂.mp (sub (mem_univ y))
  have le : L w ≤ D := (Finset.single_le_sum (f:=L) (fun z _ => (lp z).le) hw).trans
    (le_add_of_nonneg_left zero_le_one)
  let i := (F w).index
  have inst : Nonempty i.domain := ⟨(F w).parameter⟩
  let q : i.domain := ⟨i.chart y,i.chart_target ▸ i.chart.map_source hy.1.1⟩
  let G : SurfaceFrame y := ⟨i,q,(i.chart_symm_param q).symm.trans (i.chart.left_inv hy.1.1)⟩
  refine ⟨G,hy.2,?_⟩
  intro u hu
  have p := patch w u hu G.parameter.val (ball_subset_closedBall hy.1.2)
  obtain ⟨_,_,real,_⟩ := h.data u hu
  exact ⟨fun v hv => (p.1 v hv).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)),
    fun a ha => (p.2 G rfl rfl hy.2 a ha).trans
      (mul_le_mul_of_nonneg_right le ((M u).exactEnergy_nonneg real a y))⟩

end Ricci5.Kummer.Forms.IndependentMarking
