import Ricci5.KummerAdjointCoercive

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

abbrev ScalarSmoothOnK3 (f : Resolved → ℝ) := ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f

theorem test_gradient {y : Resolved} (F : SurfaceFrame y) (w : ChartDual) :
    ∃ f : Resolved → ℝ, ScalarSmoothOnK3 f ∧
      fderiv ℝ (inCoordinates F f) F.parameter.val = w := by
  obtain ⟨χ,h0,h1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed realModel
    F.chart.open_source.isClosed_compl (isClosed_singleton (x:=y))
    (disjoint_left.mpr fun z hn hz => hn ((mem_singleton_iff.mp hz).symm ▸ F.in_source)) (n:=∞)
  let f (z : Resolved) := χ z * w (F.chart z)
  refine ⟨f,?_,?_⟩
  · intro z
    by_cases hz : z ∈ F.chart.source
    · have hc := (realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds hz)
      exact (χ.contMDiff z).mul (w.contDiff.contDiffAt.contMDiffAt.comp z hc)
    apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [h0.filter_mono (nhds_le_nhdsSet hz)] with x hx
    simp [f,hx]
  have e : inCoordinates F f =ᶠ[𝓝 F.parameter.val] w := by
    have h : ∀ᶠ z in 𝓝 (F.chart.symm F.parameter.val), χ z = 1 := by
      rw [frame_inverse_parameter]
      exact h1.filter_mono (nhds_le_nhdsSet (mem_singleton y))
    have ht := frame_parameter_mem_target F
    filter_upwards [(F.chart.symm.continuousAt ht).eventually h,
      F.chart.open_target.mem_nhds ht] with x hx hv
    simp [inCoordinates,f,hx,F.chart.right_inv hv]
  rw [e.fderiv_eq,w.fderiv]

theorem scalar_constant (P : BackgroundScale) {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f)
    (hz : ∀ y, let F := P.frame y
      fderiv ℝ (inCoordinates F f) F.parameter.val = 0) (o y : Resolved) : f o = f y := by
  have zero : scalarDifferential P f = 0 := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (inCoordinates (P.frame z) f) (P.frame z).parameter.val
      (realFrame (P.frame z) v) = 0
    rw [hz z]; rfl
  have loc (z : Resolved) : ∀ᶠ w in 𝓝 z, f z = f w := by
    let F := P.frame z
    obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp (F.index.domain_open.mem_nhds F.parameter.property)
    let U := Metric.ball F.parameter.val r
    have hd : PrimitiveOn 0 U (inCoordinates F f) := by
      intro x hx
      let G := F.index.atParam ⟨x,inc hx⟩
      have e := scalarDifferential_eval P hf G
      rw [zero] at e
      have h0 : fderiv ℝ (inCoordinates G f) G.parameter.val = 0 := by
        rw [←e]
        apply ContinuousLinearMap.ext
        intro v
        rw [covChart_eval]
        rfl
      have he := ((smooth_inCoordinates hf G).differentiableAt (by simp)).hasFDerivAt
      rw [h0] at he
      exact he
    have hc : PrimitiveOn 0 U (fun _ => 0) := fun _ _ => hasFDerivAt_const _ _
    obtain ⟨c,e⟩ := primitive_match hd hc (by rw [inter_self]; exact Metric.isOpen_ball)
      (by rw [inter_self]; exact (convex_ball _ _).isPreconnected)
    have hU : F.chart z ∈ U := F.value.symm ▸ Metric.mem_ball_self hr
    filter_upwards [(F.chart.continuousAt F.in_source).preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hU),F.chart.open_source.mem_nhds F.in_source] with w hw hs
    have q := (e (F.chart z) ⟨hU,hU⟩).trans (e (F.chart w) ⟨hw,hw⟩).symm
    simpa [inCoordinates,F.chart.left_inv F.in_source,F.chart.left_inv hs] using q
  exact isPreconnected_univ.induction₂ (fun z w => f z = f w)
    (fun z _ => by simpa using loc z) (fun _ _ _ _ _ _ => Eq.trans)
    (fun _ _ _ _ => Eq.symm) (mem_univ o) (mem_univ y)
end Ricci5.Kummer.Forms.IndependentMarking
