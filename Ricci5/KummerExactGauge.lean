import Ricci5.KummerWeightedCodifferential

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact gauge variations preserve all three paired equations. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)

def scalarDifferential (P : BackgroundScale) (u : Resolved → ℝ) : RealCovector := fun y =>
  let F := P.frame y
  (fderiv ℝ (inCoordinates F u) F.parameter.val).comp (realFrame F).toContinuousLinearMap

theorem scalarDifferential_eval (P : BackgroundScale) {u : Resolved → ℝ}
    (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u) {y : Resolved} (F : SurfaceFrame y) :
    covChart (scalarDifferential P u) F.index F.parameter.val =
      fderiv ℝ (inCoordinates F u) F.parameter.val := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  let V : RealFlux := Pi.single y ((realFrame F).symm v)
  have e : V y = (realFrame F).symm v := Pi.single_eq_same _ _
  have eq := fluxTest_frame P hu V F
  unfold fluxTest at eq
  simp only [e,ContinuousLinearEquiv.apply_symm_apply] at eq
  rw [covChart_eval]
  exact eq

theorem scalarDifferential_germ (P : BackgroundScale) {u : Resolved → ℝ}
    (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u) {y : Resolved} (F : SurfaceFrame y) :
    covChart (scalarDifferential P u) F.index =ᶠ[𝓝 F.parameter.val]
      fderiv ℝ (inCoordinates F u) := by
  filter_upwards [F.index.domain_open.mem_nhds F.parameter.property] with x hx
  exact scalarDifferential_eval P hu (F.index.atParam ⟨x,hx⟩)

theorem scalarDifferential_smooth (P : BackgroundScale) {u : Resolved → ℝ}
    (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u) : SmoothCovector (scalarDifferential P u) := by
  intro y F
  exact ((smooth_inCoordinates hu F).fderiv_right (by simp)).congr_of_eventuallyEq
    (scalarDifferential_germ P hu F)

theorem scalarDifferential_closed (P : BackgroundScale) {u : Resolved → ℝ}
    (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u) : ClosedCovector (scalarDifferential P u) := by
  intro y F
  rw [(dOne_germ (scalarDifferential_germ P hu F)).self_of_nhds]
  have hf := smooth_inCoordinates hu F
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (inCoordinates F u)) F.parameter.val := hf.fderiv_right (by simp)
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,dOne_apply (hd.differentiableAt (by simp)),(hf.isSymmSndFDerivAt (by simp)).eq,sub_self]
  rfl

theorem paired_gauge (M : IndependentMarking) (P : BackgroundScale)
    {u : Resolved → ℝ} (hu : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ u)
    {a : RealCovector} (ha : SmoothCovector a) :
    M.pairedDerivative (a - scalarDifferential P u) = M.pairedDerivative a := by
  have hs : SmoothCovector (scalarDifferential P u) := scalarDifferential_smooth P hu
  rw [M.pairedDerivative_sub ha hs,(M.paired_kernel_iff hs).mpr (scalarDifferential_closed P hu),sub_zero]

end Ricci5.Kummer.Forms.IndependentMarking
