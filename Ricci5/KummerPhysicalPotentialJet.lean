import Ricci5.KummerPhysicalChartTransport

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Scalar first and second partial derivatives in the actual inverse
Kummer charts. The physical rows estimate the full real Hessian, including
its pure complex derivatives, with a single nonzero constant on each chart. -/
noncomputable section
open Set Function Filter Metric Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder RealGeometry Forms FibreWeight HodgeAffine ChartCompactness Wirtinger Concentration Annular RadialHodge

theorem patchGain_pos {P : BackgroundScale} {h : ℝ} {c : LocalPatch} (ok : Admissible P h c) (δ : ℝ) :
    0<patchGain P δ c := by
  cases c with
  | core b s p => exact multiplier_pos P.ha δ
  | shell b s r p => exact multiplier_pos (P.ha.trans_le ok.1) δ
  | window t => exact one_pos

theorem pulled_potential_smooth {P : BackgroundScale} {h : ℝ} {c : LocalPatch} (ok : Admissible P h c)
    [Nonempty (patchIndex c).domain] {x : E} (hx : x∈closedBall (0:E) h) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) :
    ContDiffAt ℝ (⊤:ℕ∞) (f ∘ realizedChart ok) x := by
  obtain ⟨p,val,_,_⟩ := physicalParameter ok hx
  let F := (patchIndex c).atParam p
  have sm := smooth_inCoordinates hf F
  change ContDiffAt ℝ (⊤:ℕ∞) (inCoordinates F f) p.val at sm
  rw [val] at sm
  have tm := ((patchCoordinates_analytic ok hx).restrict_scalars ℝ).of_le (show (↑(⊤:ℕ∞):WithTop ℕ∞)≤⊤ from le_top)
  exact sm.comp x (tm.comp x ordinaryMap.contDiff.contDiffAt)

theorem pulled_potential_gradient {P : BackgroundScale} {h δ : ℝ} {c : LocalPatch} (ok : Admissible P h c)
    [Nonempty (patchIndex c).domain] {x : E} (hx : x∈closedBall (0:E) h) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (j : I) :
    c.values P δ (scalarGradient P (fun z => (f z:ℂ))) j x=
      (patchGain P δ c/2)*LocalMetric.partialDeriv (f ∘ realizedChart ok) j x := by
  have reg : ∀ b s r p, c=.shell b s r p → lead s (r • (p+ordinaryMap x))≠0 := by
    rintro b s r p rfl
    exact shell_lead ok hx
  obtain ⟨p,val,_,_⟩ := physicalParameter ok hx
  let F := (patchIndex c).atParam p
  have sm := smooth_inCoordinates hf F
  change ContDiffAt ℝ (⊤:ℕ∞) (inCoordinates F f) p.val at sm
  rw [val] at sm
  let D := fderiv ℝ (inCoordinates F f) (physicalMap P c x)
  have dp : HasFDerivAt (physicalMap P c) (physicalDifferential ok hx : E →L[ℝ] C2) x :=
    (((patchCoordinates_analytic ok hx).differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).comp x ordinaryMap.hasFDerivAt
  have df : HasFDerivAt (f ∘ realizedChart ok) (D.comp (physicalDifferential ok hx)) x :=
    (sm.differentiableAt (by norm_num)).hasFDerivAt.comp x dp
  have cv := (gradient_pair_germ P hf F).self_of_nhds
  change ∀ v, (covPair (representative _ (patchIndex c) p.val) v).re=fderiv ℝ (inCoordinates F f) p.val v/2 at cv
  rw [val] at cv
  rw [physical_values_pull _ c reg j,LocalMetric.partialDeriv,df.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,physicalDerivative_apply,ordinaryMap_axis]
  change patchGain P δ c*(covPair (representative _ (patchIndex c) (physicalMap P c x)) _).re=_
  rw [cv]; dsimp only [D]; ring

theorem pulled_partial_smooth {P : BackgroundScale} {h : ℝ} {c : LocalPatch} (ok : Admissible P h c)
    [Nonempty (patchIndex c).domain] {x : E} (hx : x∈closedBall (0:E) h) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (j : I) :
    ContDiffAt ℝ (⊤:ℕ∞) (LocalMetric.partialDeriv (f ∘ realizedChart ok) j) x := by
  have ds := (pulled_potential_smooth ok hx hf).fderiv_right (m:=(⊤:ℕ∞)) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : E)).contDiff.contDiffAt.comp x ds

theorem pulled_potential_hessian {P : BackgroundScale} {h δ : ℝ} {c : LocalPatch} (ok : Admissible P h c)
    [Nonempty (patchIndex c).domain] {x : E} (hx : x∈ball (0:E) h) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (j i : I) :
    chartGrad (c.values P δ (scalarGradient P (fun z => (f z:ℂ)))) j i x=
      (patchGain P δ c/2)*LocalMetric.partialDeriv (LocalMetric.partialDeriv (f ∘ realizedChart ok) j) i x := by
  let U := LocalMetric.partialDeriv (f ∘ realizedChart ok) j
  let g := patchGain P δ c/2
  have eqn : c.values P δ (scalarGradient P (fun z => (f z:ℂ))) j=ᶠ[𝓝 x] g • U := by
    filter_upwards [isOpen_ball.mem_nhds hx] with v hv
    exact pulled_potential_gradient ok (ball_subset_closedBall hv) hf j
  have dv : DifferentiableAt ℝ U x := (pulled_partial_smooth ok (ball_subset_closedBall hx) hf j).differentiableAt (by norm_num)
  change fderiv ℝ _ x (Pi.single i 1)=g*(fderiv ℝ U x (Pi.single i 1))
  rw [eqn.fderiv_eq,(dv.hasFDerivAt.const_smul g).fderiv]; rfl

end Ricci5.Kummer.Variational
