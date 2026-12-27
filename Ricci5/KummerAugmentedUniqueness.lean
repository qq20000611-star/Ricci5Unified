import Ricci5.KummerMetricFluxSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniqueness for arbitrary prescribed scalar and paired data. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open DifferentialGeometry

theorem covChart_sub (a b : RealCovector) (i : ChartIndex) :
    covChart (a-b) i = covChart a i - covChart b i := by
  funext x
  by_cases h : x ∈ i.domain
  · simp only [covChart,dite_eq_left h,Pi.sub_apply]
    rfl
  simp [covChart,h]

theorem smoothCovector_sub {a b : RealCovector} (ha : SmoothCovector a)
    (hb : SmoothCovector b) : SmoothCovector (a-b) := by
  intro y F
  rw [covChart_sub]
  exact (ha F).sub (hb F)

theorem pairedDerivative_sub (M : IndependentMarking) {a b : RealCovector}
    (ha : SmoothCovector a) (hb : SmoothCovector b) :
    M.pairedDerivative (a-b) = M.pairedDerivative a - M.pairedDerivative b := by
  funext y k
  let F := M.atlas.frame y
  have da := (ha F).differentiableAt (by simp)
  have db := (hb F).differentiableAt (by simp)
  have d : dOne (covChart (a-b) F.index) F.parameter.val =
      dOne (covChart a F.index) F.parameter.val - dOne (covChart b F.index) F.parameter.val := by
    rw [covChart_sub]
    ext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,ContinuousAlternatingMap.sub_apply,dOne_apply (da.sub db),dOne_apply da,dOne_apply db,
      fderiv_sub da db]
    simp
    ring
  let e := M.markedTest (component k)
  change testCoordinate (a-b) e F.index F.parameter.val =
    testCoordinate a e F.index F.parameter.val - testCoordinate b e F.index F.parameter.val
  unfold testCoordinate
  rw [d,←sub_div]
  congr 1
  simp [formPfCross,formPf,pf,sub_eq_add_neg,ContinuousAlternatingMap.add_apply]
  ring

theorem dualFlux_sub (M : IndependentMarking) (g : SmoothRiemannianMetric realModel Resolved)
    (a b : RealCovector) : M.dualFlux g (a-b) = M.dualFlux g a - M.dualFlux g b := by
  funext y
  have e : ((a-b) y).toLinearMap = (a y).toLinearMap - (b y).toLinearMap := rfl
  change M.volumeFactor y • raisedCovector g (a-b) y =
    M.volumeFactor y • raisedCovector g a y - M.volumeFactor y • raisedCovector g b y
  unfold raisedCovector
  rw [e,map_sub,smul_sub]

theorem divergence_difference {V W : RealFlux} (hv : SmoothFlux V) (hw : SmoothFlux W)
    {d e₀ : Resolved → ℝ} (hd : IsFlatDivergence V d) (hd' : IsFlatDivergence W e₀) :
    IsFlatDivergence (V-W) (d-e₀) := by
  intro y F
  have sub (k) : fluxChart (V-W) F.index k = fluxChart V F.index k - fluxChart W F.index k := by
    funext x
    by_cases hx : x ∈ F.index.domain <;> simp [fluxChart,hx]
  have e : chartDiv (fluxChart (V-W) F.index) F.parameter.val =
      chartDiv (fluxChart V F.index) F.parameter.val - chartDiv (fluxChart W F.index) F.parameter.val := by
    unfold chartDiv
    rw [←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub,fderiv_sub ((hv F k).differentiableAt (by simp)) ((hw F k).differentiableAt (by simp))]
    rfl
  rw [e,←hd F,←hd' F]
  rfl

theorem divergence_sub {V W : RealFlux} (hv : SmoothFlux V) (hw : SmoothFlux W)
    {d : Resolved → ℝ} (hd : IsFlatDivergence V d) (hd' : IsFlatDivergence W d) :
    IsFlatDivergence (V-W) 0 := by
  have eq : IsFlatDivergence (V-W) (d-d) := divergence_difference hv hw hd hd'
  rw [sub_self] at eq
  intro y F
  exact eq F

theorem augmented_unique (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : SmoothRiemannianMetric realModel Resolved)
    {a b : RealCovector} (ha : SmoothCovector a) (hb : SmoothCovector b)
    {f : Resolved → ℝ} {u : Resolved → Period} {c d : ℝ} {v w : Period}
    (h₁ : M.ScalarEquation (M.dualFlux g a) f c)
    (h₂ : M.pairedDerivative a + M.basisTerm v = u)
    (h₃ : M.ScalarEquation (M.dualFlux g b) f d)
    (h₄ : M.pairedDerivative b + M.basisTerm w = u) :
    a = b ∧ c = d ∧ v = w := by
  obtain ⟨hc,hv,div₁,der₁⟩ :=
    (M.augmented_split_iff h hp (M.dualFlux_smooth h g ha) ha f u c v).mp ⟨h₁,h₂⟩
  obtain ⟨hd,hw,div₂,der₂⟩ :=
    (M.augmented_split_iff h hp (M.dualFlux_smooth h g hb) hb f u d w).mp ⟨h₃,h₄⟩
  refine ⟨sub_eq_zero.mp ?_,hc.trans hd.symm,hv.trans hw.symm⟩
  have hs : SmoothCovector (a-b) := smoothCovector_sub (a:=a) (b:=b) ha hb
  have closed : ClosedCovector (a-b) := (M.paired_kernel_iff hs).mp (by
    rw [M.pairedDerivative_sub ha hb,der₁,der₂,sub_self])
  have div : IsFlatDivergence (M.dualFlux g (a-b)) 0 := by
    rw [M.dualFlux_sub]
    exact divergence_sub (M.dualFlux_smooth h g ha) (M.dualFlux_smooth h g hb) div₁ div₂
  exact flux_rigidity hs closed M.atlas (M.dualFlux_smooth h g hs) div (M.dualFlux_positive h g _)

end Ricci5.Kummer.Forms.IndependentMarking
