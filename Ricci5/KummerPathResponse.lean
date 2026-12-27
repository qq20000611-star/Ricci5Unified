import Ricci5.KummerGaugeResponse

/-! Pullback of a response by a smooth parameter path. We keep all
directions, including time. Translation invariance only needs a germ. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
local notation "∞" => (⊤ : ℕ∞)
variable {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] W} {φ : X → Tip → ℝ}

def responseForm (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] W) (φ : X → Tip → ℝ) (z : X) :
    X →L[ℝ] W := (L (φ z)).comp (fderiv ℝ φ z)

theorem responseForm_smooth {U : Set (Tip → ℝ)} {S : Set X}
    (hl : ContDiffOn ℝ ∞ L U) (hop : IsOpen S) (hφ : ContDiffOn ℝ ∞ φ S)
    (hit : MapsTo φ S U) : ContDiffOn ℝ ∞ (responseForm L φ) S := by
  exact (hl.comp hφ hit).clm_comp (hφ.fderiv_of_isOpen hop (by simp))

theorem responseForm_period (L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] W) {z c : X}
    (per : ∀ᶠ v in 𝓝 z, φ (v+c) = φ v) (reg : DifferentiableAt ℝ φ (z+c)) :
    responseForm L φ (z+c) = responseForm L φ z := by
  have der := reg.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const c)
  have same : fderiv ℝ φ z = fderiv ℝ φ (z+c) := by
    exact (der.congr_of_eventuallyEq (Filter.EventuallyEq.symm per)).fderiv
  unfold responseForm
  rw [per.self_of_nhds,same]

theorem responseForm_bound {z : X} {C : ℝ} (b : ‖L (φ z)‖ ≤ C) (d : X) :
    ‖responseForm L φ z d‖ ≤ C * ‖fderiv ℝ φ z d‖ :=
  ((L (φ z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

theorem smooth_gauge_response_bound {U : Set (Tip → ℝ)}
    {G : (Tip → ℝ) → (Tip → ℝ) → W → Prop} {C : ℝ} (hc : 0 ≤ C)
    (graph : ∀ u ∈ U, GaugeGraph (G u))
    (get : ∀ h : Tip → ℝ, ‖h‖ ≤ 1 → ∃ w : (Tip → ℝ) → W,
      ContDiffOn ℝ ∞ w U ∧ ∀ u ∈ U, (∀ v, G u h v ↔ v = w u) ∧ ‖w u‖ ≤ C) :
    ∃ L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] W, ContDiffOn ℝ ∞ L U ∧
      ∀ u ∈ U, ‖L u‖ ≤ C ∧ ∀ h v, G u h v ↔ v = L u h := by
  obtain ⟨L,sm,eq⟩ := smooth_gauge_response graph (by
    intro h hh
    obtain ⟨w,s,t⟩ := get h hh
    exact ⟨w,s,fun u hu => (t u hu).1⟩)
  refine ⟨L,sm,fun u hu => ⟨?_,eq u hu⟩⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro h hh
  obtain ⟨w,_,t⟩ := get h hh.le
  obtain ⟨un,b⟩ := t u hu
  rw [← (eq u hu h _).mp ((un _).mpr rfl)]
  exact b

end Ricci5.Kummer.RealGeometry
