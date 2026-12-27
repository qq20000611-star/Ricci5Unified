import Ricci5.KummerAxisEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Centering at the integrated Gram removes the mixed term. -/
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


theorem axisGram_variance (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    (det : M.densityClose) {ε : ℝ} (he : ∀ y, |(M.wedgeDensity y).det-1| ≤ ε)
    (i j : Fin 3) :
    let f := fun y => (M.axisGram A y i j - (1:Mat) i j)^2
    Integrable f flatMeasure ∧
      (∫ y, f y ∂flatMeasure) ≤ 2*ε*(∑ b, magnitude (p b)^2) := by
  intro f
  let c := (1:Mat) i j - A i ⬝ᵥ A j
  let z (y : Resolved) := M.axisGram A y i j - (1:Mat) i j
  let d (y : Resolved) := 1 - (M.wedgeDensity y).det
  obtain ⟨ig,eq⟩ := M.axis_integral h A i j
  obtain ⟨im,em⟩ := M.det_integral h
  have iz : Integrable z flatMeasure := ig.sub (integrable_const _)
  have id : Integrable d flatMeasure := (integrable_const _).sub im
  have zero : (∫ y, z y ∂flatMeasure) = 0 := by
    unfold z
    rw [integral_sub ig (integrable_const _),integral_const,probReal_univ,one_smul,eq,hn,sub_self]
  have mass : (∫ y, d y ∂flatMeasure) = (∑ b, magnitude (p b)^2)/2 := by
    unfold d
    rw [integral_sub (integrable_const _) im,integral_const,probReal_univ,one_smul,em]
    ring
  let B (y) := 4*ε*d y - 2*c*z y
  have major (y) : f y ≤ B y := by
    have e : (z y+c)^2 ≤ 4*ε*d y := by
      unfold z c d
      rw [sub_add_sub_cancel]
      exact M.axisGram_deviation_sq h hn det i j y (he y)
    change z y ^ 2 ≤ 4*ε*d y - 2*c*z y
    linarith only [e,sq_nonneg c]
  have ib : Integrable B flatMeasure := (id.const_mul _).sub (iz.const_mul _)
  have fi : Integrable f flatMeasure := by
    apply ib.mono' (iz.aestronglyMeasurable.pow 2)
    filter_upwards with y
    change ‖f y‖ ≤ B y
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f y from sq_nonneg _)]
    exact major y
  refine ⟨fi,(integral_mono fi ib major).trans ?_⟩
  unfold B
  rw [integral_sub (id.const_mul _) (iz.const_mul _),integral_const_mul,integral_const_mul,
    zero,mass]
  exact le_of_eq (by ring)

def originTriple : SmoothPotentialTriple := by
  refine ⟨0,?_⟩
  intro i y F
  have eq : covChart 0 F.index = 0 := by
    simpa using covChart_sub 0 0 F.index
  change ContDiffAt ℝ ∞ (covChart 0 F.index) F.parameter.val
  rw [eq]
  exact contDiffAt_const

theorem origin_quadratic (M : IndependentMarking) (y : Resolved) :
    M.quadraticRows originTriple.val y = 0 := by
  let F := M.atlas.frame y
  have z : exactTest 0 F.index F.parameter.val = 0 := by
    simpa using exactTest_sub_frame (a:=0) (b:=0) (originTriple.property 0)
      (originTriple.property 0) F
  ext i j
  change formPfCross (exactTest 0 F.index F.parameter.val) (exactTest 0 F.index F.parameter.val) /
    (2*Complex.normSq F.index.areaCoefficient) = 0
  rw [z]
  simp [formPfCross,formPf,pf]


end Ricci5.Kummer.Forms.IndependentMarking
