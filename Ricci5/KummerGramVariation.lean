import Ricci5.KummerPerfectKernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Exact quadratic variation along smooth global perturbations. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Matrix

theorem covChart_along (a b : RealCovector) (t : ℝ) (i : ChartIndex) :
    covChart (a + t • b) i = covChart a i + t • covChart b i := by
  funext x
  by_cases h : x ∈ i.domain
  · simp only [covChart,dite_eq_left h,Pi.add_apply,Pi.smul_apply]
    rfl
  simp [covChart,h]

theorem corrected_along (M : IndependentMarking) (A : Mat) {a b : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (hb : ∀ i, SmoothCovector (b i))
    (t : ℝ) {y : Resolved} (F : SurfaceFrame y) (i : Fin 3) :
    M.correctedTest A (a + t • b) i F.index F.parameter.val =
      M.correctedTest A a i F.index F.parameter.val +
        t • exactTest (b i) F.index F.parameter.val := by
  have as : asOne (covChart (a i + t • b i) F.index) =
      asOne (covChart (a i) F.index) + t • asOne (covChart (b i) F.index) := by
    rw [covChart_along]
    funext x
    simp only [asOne,Pi.add_apply,Pi.smul_apply,map_add,map_smul]
  have da := (asOne_smoothAt (ha i F)).differentiableAt (by simp)
  have db := (asOne_smoothAt (hb i F)).differentiableAt (by simp)
  simp only [correctedTest,Pi.add_apply,Pi.smul_apply,exactTest,dOne,as,
    extDeriv_add da (db.const_smul t),extDeriv_smul,add_assoc]

theorem wedge_along (A B U V : Two) (t : ℝ) :
    formPfCross (A + t • U) (B + t • V) =
      formPfCross A B + t * (formPfCross U B + formPfCross V A) + t^2 * formPfCross U V := by
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  ring

theorem correctedGram_along (M : IndependentMarking) (A : Mat) {a b : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (hb : ∀ i, SmoothCovector (b i))
    (t : ℝ) (y : Resolved) (i j : Fin 3) :
    M.correctedGram A (a + t • b) y i j = M.correctedGram A a y i j +
      t * (M.tangentRows A a b y i j + M.tangentRows A a b y j i) +
      t^2 * M.quadraticRows b y i j := by
  let F := M.atlas.frame y
  simp only [correctedGram,M.corrected_along A ha hb t F,wedge_along,
    tangentRows,quadraticRows,testMoment,testCoordinate,exactTest,F]
  ring

theorem correctedGram_deriv (M : IndependentMarking) (A : Mat) {a b : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (hb : ∀ i, SmoothCovector (b i))
    (y : Resolved) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => M.correctedGram A (a + t • b) y i j)
      (M.tangentRows A a b y i j + M.tangentRows A a b y j i) 0 := by
  simp_rw [M.correctedGram_along A ha hb]
  have h := hasDerivAt_id' (0:ℝ)
  simpa using! (((h.mul_const (M.tangentRows A a b y i j + M.tangentRows A a b y j i)).const_add
    (M.correctedGram A a y i j)).add ((h.pow 2).mul_const (M.quadraticRows b y i j)))

/-- Vanishing first variation in symmetric gauge at a perfect solution is
equivalent to vanishing of the exact variations, in every active frame. -/
theorem gram_deriv_kernel (M : IndependentMarking) {A : Mat} {a b : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (hp : ∀ y, M.correctedGram A a y = 1)
    (hb : ∀ i, SmoothCovector (b i)) :
    (∀ y, (∀ i j, HasDerivAt (fun t : ℝ => M.correctedGram A (a + t • b) y i j) 0 0) ∧
      (M.tangentRows A a b y)ᵀ = M.tangentRows A a b y) ↔
    ∀ i, ∀ {y : Resolved} (G : SurfaceFrame y), y ∈ G.index.active M.atlas.S →
      dOne (covChart (b i) G.index) G.parameter.val = 0 := by
  rw [←M.perfect_tangent_kernel ha hp hb]
  apply forall_congr'
  intro y
  apply and_congr_left'
  constructor
  · intro h
    ext i j
    exact (M.correctedGram_deriv A ha hb y i j).unique (h i j)
  · intro h i j
    have e := congrFun (congrFun h i) j
    rw [Matrix.add_apply,transpose_apply,Matrix.zero_apply] at e
    have d := M.correctedGram_deriv A ha hb y i j
    rw [e] at d
    exact d

end Ricci5.Kummer.Forms.IndependentMarking
