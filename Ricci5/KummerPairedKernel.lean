import Ricci5.KummerMarkedPositivePlane
import Ricci5.KummerGlobalFluxStokes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Kernel of the three paired exterior derivatives on the marked Kummer surface.
The statement gives closedness, without assuming exactness of closed covectors. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)

def ClosedCovector (a : RealCovector) : Prop :=
  ∀ {y : Resolved} (F : SurfaceFrame y), dOne (covChart a F.index) F.parameter.val = 0

theorem negative_exactSquare (M : IndependentMarking) {a : RealCovector}
    (ha : SmoothCovector a) {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    (hz : M.pairedDerivative a y = 0) (hne : dOne (covChart a F.index) F.parameter.val ≠ 0) :
    M.exactSquare a y < 0 := by
  let B := dOne (covChart a F.index) F.parameter.val
  let U (k) := M.markedTest (component k) F.index F.parameter.val
  have ort (k) : formPfCross B (U k) = 0 := by
    have h : M.wedgeMoment a (component k) y = 0 := congrFun hz k
    rw [M.wedgeMoment_frame ha rfl F hf] at h
    exact (div_eq_zero_iff.mp h).resolve_right (area_nonzero _)
  have full (v : Period) : formPfCross B (M.markedPlane F.index F.parameter.val v) = 0 := by
    rw [show M.markedPlane F.index F.parameter.val = tripleMap U from rfl,cross_linear]
    simp [ort]
  have n := negative_complement _ (M.markedPlane_positive F.index F.parameter.val) full hne
  have pos : 0 < Complex.normSq F.index.areaCoefficient :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (fun h => area_nonzero F.index (by rw [←h,mul_zero]))
  rw [M.exactSquare_frame ha F hf]
  exact div_neg_of_neg_of_pos n pos

theorem paired_kernel_iff (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a) :
    M.pairedDerivative a = 0 ↔ ClosedCovector a := by
  constructor
  · intro h
    have nonpos (y : Resolved) : M.exactSquare a y ≤ 0 := by
      let F := M.atlas.frame y
      by_cases hn : dOne (covChart a F.index) F.parameter.val = 0
      · rw [M.exactSquare_frame ha F (M.atlas.frame_active _),hn]
        simp [formPf,pf]
      exact (M.negative_exactSquare ha F (M.atlas.frame_active _) (congrFun h y) hn).le
    have zero := M.exactSquare_zero_of_nonpos ha nonpos
    intro y F
    let G := M.atlas.frame y
    have dz : dOne (covChart a G.index) G.parameter.val = 0 := by
      by_contra ne
      have neg := M.negative_exactSquare ha G (M.atlas.frame_active _) (congrFun h y) ne
      exact neg.ne (congrFun zero y)
    ext p
    have hp : p = ![p 0,p 1] := by funext i; fin_cases i <;> rfl
    rw [hp,covDerivative_change ha F G,dz]
    rfl
  · intro ha'
    funext y k
    let F := M.atlas.frame y
    change M.wedgeCoordinate a (component k) F.index F.parameter.val = 0
    rw [wedgeCoordinate,testCoordinate,ha' F]
    simp [formPfCross,formPf,pf]

theorem augmented_homogeneous_iff (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8)
    {V : RealFlux} (hV : SmoothFlux V) {a : RealCovector} (ha : SmoothCovector a)
    (c : ℝ) (v : Period) :
    (M.ScalarEquation V 0 c ∧ M.pairedDerivative a + M.basisTerm v = 0) ↔
      c = 0 ∧ v = 0 ∧ IsFlatDivergence V 0 ∧ ClosedCovector a := by
  have h0 : harmonicCoeff p 0 = 0 := by
    have e : moment 0 = 0 := by funext i; simp [moment]
    rw [harmonicCoeff,e,Matrix.mulVec_zero]
  have b0 : M.basisTerm 0 = 0 := by
    funext y
    exact Matrix.mulVec_zero _
  have s0 : M.scalarCoeff 0 = 0 := by simp [scalarCoeff]
  rw [M.augmented_split_iff h hp hV ha,s0,h0,removeMoments,h0,b0,sub_zero,M.paired_kernel_iff ha]
  simp
  intros
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
