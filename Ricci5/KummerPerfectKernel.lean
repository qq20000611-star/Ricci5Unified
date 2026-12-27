import Ricci5.KummerCorrectedPlane

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Infinitesimal rigidity in the symmetric gauge at a perfect triple.
This concerns exact two-forms. Their one-form potentials need not vanish. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Matrix

theorem perfect_row_kernel (M : IndependentMarking) {A : Mat} {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (hp : ∀ y, M.correctedGram A a y = 1)
    {b : RealCovector} (hb : SmoothCovector b) :
    (∀ j, M.testMoment b (M.correctedTest A a j) = 0) ↔
    ∀ {y : Resolved} (G : SurfaceFrame y), y ∈ G.index.active M.atlas.S →
      dOne (covChart b G.index) G.parameter.val = 0 := by
  constructor
  · intro hz
    have strict {y : Resolved} (G : SurfaceFrame y) (hg : y ∈ G.index.active M.atlas.S)
        (hn : dOne (covChart b G.index) G.parameter.val ≠ 0) : M.exactSquare b y < 0 := by
      let B := dOne (covChart b G.index) G.parameter.val
      let U := fun i => M.correctedTest A a i G.index G.parameter.val
      have orth (j) : formPfCross B (U j) = 0 := by
        have h := congrFun (hz j) y
        rw [M.testMoment_frame hb (M.corrected_regular A ha j) G hg] at h
        exact (div_eq_zero_iff.mp h).resolve_right (area_nonzero G.index)
      have perp (v) : formPfCross B (tripleMap U v) = 0 := by
        rw [cross_linear,orth,orth,orth]
        ring
      have neg := negative_complement (tripleMap U) (M.corrected_positive ha (hp y) G hg) perp hn
      have pos : 0 < Complex.normSq G.index.areaCoefficient :=
        lt_of_le_of_ne (Complex.normSq_nonneg _) (right_ne_zero_of_mul (area_nonzero _)).symm
      rw [M.exactSquare_frame hb G hg]
      exact div_neg_of_neg_of_pos neg pos
    have nonpos (y) : M.exactSquare b y ≤ 0 := by
      let F := M.atlas.frame y
      have hf := M.atlas.frame_active y
      by_cases h : dOne (covChart b F.index) F.parameter.val = 0
      · rw [M.exactSquare_frame hb F hf,h]
        simp [formPf,pf]
      exact (strict F hf h).le
    have van := M.exactSquare_zero_of_nonpos hb nonpos
    intro y G hg
    by_contra h
    have n := strict G hg h
    rw [van,Pi.zero_apply] at n
    exact (lt_irrefl _) n
  · intro h j
    funext y
    let G := M.atlas.frame y
    have hg := M.atlas.frame_active y
    rw [M.testMoment_frame hb (M.corrected_regular A ha j) G hg,testCoordinate,h G hg]
    simp [formPfCross,formPf,pf]

def tangentRows (M : IndependentMarking) (A : Mat) (a b : Potentials) (y : Resolved) : Mat :=
  fun i j => M.testMoment (b i) (M.correctedTest A a j) y

theorem perfect_tangent_kernel (M : IndependentMarking) {A : Mat} {a b : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) (hp : ∀ y, M.correctedGram A a y = 1)
    (hb : ∀ i, SmoothCovector (b i)) :
    (∀ y, M.tangentRows A a b y + (M.tangentRows A a b y)ᵀ = 0 ∧
      (M.tangentRows A a b y)ᵀ = M.tangentRows A a b y) ↔
    ∀ i, ∀ {y : Resolved} (G : SurfaceFrame y), y ∈ G.index.active M.atlas.S →
      dOne (covChart (b i) G.index) G.parameter.val = 0 := by
  constructor
  · intro h i
    apply (M.perfect_row_kernel ha hp (hb i)).mp
    intro j
    funext y
    obtain ⟨v,s⟩ := h y
    rw [s] at v
    have e := congrFun (congrFun v i) j
    rw [Matrix.add_apply,Matrix.zero_apply] at e
    change M.tangentRows A a b y i j = 0
    linarith
  · intro h y
    have e : M.tangentRows A a b y = 0 := by
      ext i j
      exact congrFun ((M.perfect_row_kernel ha hp (hb i)).mpr (h i) j) y
    rw [e,transpose_zero,add_zero]
    exact ⟨rfl,rfl⟩

end Ricci5.Kummer.Forms.IndependentMarking
