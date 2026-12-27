import Ricci5.KummerPeriodIntegrals

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Closed definite triples with the prescribed periods and integrated
intersection matrix I, in one fixed exterior atlas. This is an integral
normalization. Pointwise perfection is a separate elliptic problem. -/
noncomputable section
open Matrix Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold Matrix.Norms.Operator
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem realized_normalization (M : IndependentMarking) {a : ℝ} {p v u : Labels}
    {s : Tip → Bool} (h : M.Realizes (relativePeriod a p v) s)
    (reg : Regular (-(a^4),p+v)) (back : changeLabels (-(a^4)) (p+v) = p+u) :
    let A := normalizer a (p+v)
    A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
    (∀ i w, ContDiff ℝ (⊤ : ℕ∞) (bundled (M.field (axis (Aᵀ *ᵥ w)) i)) ∧
      extDeriv (bundled (M.field (axis (Aᵀ *ᵥ w)) i)) = 0) ∧
    (∀ i x, ∃ L : C2 ≃L[ℝ] C2, ∀ w : Period, w ≠ 0 →
      0 < pf (M.field (axis (Aᵀ *ᵥ w)) i x) (L ∘ oriented)) ∧
    (∀ b side i, (∫ z : ℂ, M.axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
    ∀ i j, Integrable (fun y => M.axisGram A y i j) flatMeasure ∧
      (∫ y, M.axisGram A y i j ∂flatMeasure) = (1 : Mat) i j := by
  intro A
  have e : intersection (relativePeriod a p v) = 1 + (-(a^4)) • scatter (p+v) :=
    (physical_gram a (p+v)).symm
  have norm : A * intersection (relativePeriod a p v) * Aᵀ = 1 := by
    rw [e]
    exact reg.2.2.2.1
  refine ⟨norm,fun i w => M.smooth_closed _ i,?_,?_,?_⟩
  · intro i x
    obtain ⟨L,hl⟩ := M.definite i x
    exact ⟨L,fun w hw => hl _ rfl (axis_nonzero norm hw)⟩
  · intro b side i
    rw [M.axis_period h]
    have hb : A *ᵥ (p+v) b = (p+u) b := congrFun back b
    change (A *ᵥ (a^2 • (p+v) b)) i = (a^2 • (p+u) b) i
    rw [Matrix.mulVec_smul,hb]
  · intro i j
    obtain ⟨hi,eq⟩ := M.axis_integral h A i j
    rw [norm] at eq
    exact ⟨hi,eq⟩

end Ricci5.Kummer.Forms.IndependentMarking
