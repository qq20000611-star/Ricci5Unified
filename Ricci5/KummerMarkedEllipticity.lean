import Ricci5.KummerMarkedSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Identify the invertible symbol by the commutator with scalar multiplication. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open RealCoordinates
open DifferentialGeometry

theorem dOne_cut (a : RealCovector) (ha : SmoothCovector a)
    {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f)
    {y : Resolved} (F : SurfaceFrame y) :
    dOne (covChart (cutCov f a) F.index) F.parameter.val =
      f y • dOne (covChart a F.index) F.parameter.val +
        simpleTwo (fderiv ℝ (inCoordinates F f) F.parameter.val)
          (covChart a F.index F.parameter.val) := by
  let : Nonempty F.index.domain := ⟨F.parameter⟩
  have df := (smooth_inCoordinates hf F).differentiableAt (by simp)
  have da := (ha F).differentiableAt (by simp)
  rw [show covChart (cutCov f a) F.index = inCoordinates F f • covChart a F.index from
    funext (cutCov_eval f a F.index)]
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    dOne_apply (df.smul da),dOne_apply da,simpleTwo_eval,fderiv_smul df da]
  simp [inCoordinates,frame_inverse_parameter]
  ring

theorem paired_symbol (M : IndependentMarking) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (y : Resolved) :
    M.pairedDerivative (cutCov f a) y =
      f y • M.pairedDerivative a y +
      (M.markedSymbol g (scalarDifferential M.atlas f y) (raisedCovector g a y)).2 := by
  let F := M.atlas.frame y
  let R := M.pairRows F.index F.parameter.val
  let ξ := scalarDifferential M.atlas f y
  have d : fderiv ℝ (inCoordinates F f) F.parameter.val =
      ξ.comp (realFrame F).symm.toContinuousLinearMap := by
    rw [←scalarDifferential_eval M.atlas hf F]
    exact ContinuousLinearMap.ext (covChart_eval _ F)
  have e : covChart a F.index F.parameter.val = chartLower g F (raisedCovector g a y) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [covChart_eval]
    exact (raisedCovector_pair g a y _).symm
  change R (dOne (covChart (cutCov f a) F.index) F.parameter.val) =
    f y • R (dOne (covChart a F.index) F.parameter.val) + _
  rw [dOne_cut a ha hf F,map_add,map_smul,d,e]
  rfl

theorem dualFlux_cut (M : IndependentMarking) (g : SmoothRiemannianMetric realModel Resolved)
    (f : Resolved → ℝ) (a : RealCovector) :
    M.dualFlux g (cutCov f a) = cutFlux (M.dualFlux g a) f := by
  funext y
  have e : ((cutCov f a) y).toLinearMap = f y • (a y).toLinearMap := rfl
  change M.volumeFactor y • raisedCovector g (cutCov f a) y =
    f y • M.volumeFactor y • raisedCovector g a y
  rw [raisedCovector,raisedCovector,e,map_smul,smul_comm]

theorem scalar_symbol (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (y : Resolved) :
    M.weightedCodifferential g (cutCov f a) y =
      f y * M.weightedCodifferential g a y - scalarDifferential M.atlas f y (raisedCovector g a y) := by
  let V := M.dualFlux g a
  let P := M.atlas
  let F := P.frame y
  have hv : SmoothFlux V := M.dualFlux_smooth h g ha
  have eq : flatDivergence P (cutFlux V f) y = weightedDiv P f V (flatDivergence P V) y :=
    (flatDivergence_spec P (cutFlux_smooth hv hf) F).trans
      (cutFlux_product P hv (flatDivergence_spec P hv) hf F).symm
  have val : fluxTest P f V y = M.volumeFactor y *
      scalarDifferential P f y (raisedCovector g a y) := by
    change scalarDifferential P f y (M.volumeFactor y • raisedCovector g a y) = _
    rw [map_smul,smul_eq_mul]
  rw [weightedCodifferential,M.dualFlux_cut,eq,weightedDiv,val,weightedCodifferential]
  have hn := (M.markedVolume_pos h y).ne'
  unfold V P
  field_simp
  ring

def markedOperator (M : IndependentMarking) (g : SmoothRiemannianMetric realModel Resolved)
    (a : RealCovector) (y : Resolved) : ℝ × Period :=
  (M.weightedCodifferential g a y, M.pairedDerivative a y)

theorem markedOperator_leibniz (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (y : Resolved) :
    M.markedOperator g (cutCov f a) y = f y • M.markedOperator g a y +
      M.markedSymbol g (scalarDifferential M.atlas f y) (raisedCovector g a y) := by
  apply Prod.ext
  · exact M.scalar_symbol h g ha hf y
  · exact M.paired_symbol g ha hf y

end Ricci5.Kummer.Forms.IndependentMarking
