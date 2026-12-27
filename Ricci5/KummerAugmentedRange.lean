import Ricci5.KummerFluxPoisson

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact reduction of smooth augmented solvability to the range of the
three exterior pairings. No compatibility condition on scalar data remains. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open DifferentialGeometry

theorem scalar_gauge_fix (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) :
    ∃ u : C^∞⟮realModel, Resolved; ℝ⟯,
      let b := a - scalarDifferential M.atlas u
      SmoothCovector b ∧ M.ScalarEquation (M.dualFlux g b) f (M.scalarCoeff f) ∧
        M.pairedDerivative b = M.pairedDerivative a := by
  let V := M.dualFlux g a
  let d := flatDivergence M.atlas V
  let w := fun y => (f y - M.scalarCoeff f) * M.volumeFactor y
  have hv : SmoothFlux V := M.dualFlux_smooth h g ha
  have hd : IsFlatDivergence V d := flatDivergence_spec M.atlas hv
  have hs : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ d := flatDivergence_smooth M.atlas hv
  have hw : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ w :=
    (hf.sub contMDiff_const).mul (M.volumeFactor_smooth h)
  have hi : Integrable (fun y => f y * M.volumeFactor y) flatMeasure :=
    (hf.continuous.mul (M.volumeFactor_smooth h).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have wz : (∫ y, w y ∂flatMeasure) = 0 := (M.scalar_unique h hp hi _).mpr rfl
  have z : (∫ y, (d+w) y ∂flatMeasure) = 0 := by
    simp only [Pi.add_apply]
    rw [integral_add (hs.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hw.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_flat_divergence M.atlas hv hd,wz,add_zero]
  obtain ⟨u,hu⟩ := M.solve_dual_flux h g (hs.add hw) z
  let b := scalarDifferential M.atlas u
  have hb : SmoothCovector b := scalarDifferential_smooth M.atlas u.contMDiff
  refine ⟨u,smoothCovector_sub ha hb,?_,M.paired_gauge M.atlas u.contMDiff ha⟩
  change M.ScalarEquation (M.dualFlux g (a-b)) f _
  rw [M.dualFlux_sub,ScalarEquation,show (fun y => (M.scalarCoeff f - f y) * M.volumeFactor y) =
    d - (d+w) by funext y; simp only [Pi.sub_apply,Pi.add_apply,w]; ring]
  intro y F
  exact divergence_difference hv (M.dualFlux_smooth h g hb) hd hu F

theorem augmented_range_iff (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : SmoothRiemannianMetric realModel Resolved)
    {f : Resolved → ℝ} (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) (u : Resolved → Period) :
    (∃ a : RealCovector, SmoothCovector a ∧ ∃ c v,
      M.ScalarEquation (M.dualFlux g a) f c ∧ M.pairedDerivative a + M.basisTerm v = u) ↔
    (∃ a : RealCovector, SmoothCovector a ∧ M.pairedDerivative a = M.removeMoments p u) := by
  constructor
  · rintro ⟨a,ha,c,v,hs,hd⟩
    exact ⟨a,ha,(M.paired_augmented_unique h hp ha hd).2⟩
  · rintro ⟨a,ha,eq⟩
    obtain ⟨w,hw,hs,he⟩ := M.scalar_gauge_fix h hp g ha hf
    refine ⟨_,hw,M.scalarCoeff f,harmonicCoeff p u,hs,?_⟩
    rw [he,eq,removeMoments,sub_add_cancel]

theorem unique_gauge_representative (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : SmoothRiemannianMetric realModel Resolved)
    {a : RealCovector} (ha : SmoothCovector a) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ f) :
    ∃! b : RealCovector, SmoothCovector b ∧ M.ScalarEquation (M.dualFlux g b) f (M.scalarCoeff f) ∧
      M.pairedDerivative b = M.pairedDerivative a := by
  obtain ⟨u,hu,hs,he⟩ := M.scalar_gauge_fix h hp g ha hf
  refine ⟨_,⟨hu,hs,he⟩,?_⟩
  rintro b ⟨hb,hb₁,hb₂⟩
  exact (M.augmented_unique h hp g hb hu hb₁ (v:=0) rfl hs
    (w:=0) (by rw [he,hb₂])).1

end Ricci5.Kummer.Forms.IndependentMarking
