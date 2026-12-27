import Ricci5.CapBlowupLimits
import Ricci5.FlatHeatExhaustion
import Ricci5.KummerChartCompactness

/-! Selection of the inner, neck and outer regimes, using the mass scale
divided by the outer radius. In both flat regimes a comparison on
finite windows replaces extraction of a limiting solution. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.CapHeat

inductive Observation (v : ℕ → ℝ) : Prop
  | limit (r b : ℝ) (model : ModelValue r) (converges : Tendsto v atTop (𝓝 (b*r)))
  | flat (windows : FlatHeat.FlatWitness v)

theorem Observation.vanish {v : ℕ → ℝ} (h : Observation v) (nn : ∀ k, 0≤v k) :
    Tendsto v atTop (𝓝 0) := by
  cases h with
  | limit r b model lim => simpa only [model.zero,mul_zero] using lim
  | flat w => exact w.vanish nn

/-- The intended radii are a/R and max(a,r)/R. Only the bounded core
ratio requires a subsequential model. The two flat hypotheses concern
prelimit sections and their heat residuals. -/
structure RescaledCharts (v : ℕ → ℝ) where
  a : ℕ → ℝ
  r : ℕ → ℝ
  positive : ∀ k, 0<a k
  inner : ∀ k, a k≤r k
  outer : ∀ k, r k≤1
  shrink : Tendsto a atTop (𝓝 0)
  core : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (r ∘ φ) atTop (𝓝 0) →
    ∀ L : ℝ, 1≤L → Tendsto (fun k => r (φ k)/a (φ k)) atTop (𝓝 L) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Observation (v ∘ (φ ∘ ψ))
  neck : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (r ∘ φ) atTop (𝓝 0) →
    Tendsto (fun k => r (φ k)/a (φ k)) atTop atTop →
    Nonempty (FlatHeat.FlatWitness (v ∘ φ))
  edge : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ρ : ℝ, 0<ρ →
    Tendsto (r ∘ φ) atTop (𝓝 ρ) → Tendsto (fun k => a (φ k)/r (φ k)) atTop (𝓝 0) →
    Nonempty (FlatHeat.FlatWitness (v ∘ φ))

theorem RescaledCharts.select {v : ℕ → ℝ} (h : RescaledCharts v) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Observation (v ∘ φ) := by
  obtain ⟨φ,hm,alt⟩ := ChartCompactness.scale_subsequence h.positive h.inner h.outer h.shrink
  rcases alt with ⟨ρ,hρ,hr,ha⟩|⟨hr,⟨L,hL,hl⟩|large⟩
  · obtain ⟨w⟩ := h.edge φ hm ρ hρ hr ha
    exact ⟨φ,hm,.flat w⟩
  · obtain ⟨ψ,hs,w⟩ := h.core φ hm hr L hL hl
    exact ⟨φ ∘ ψ,hm.comp hs,w⟩
  · obtain ⟨w⟩ := h.neck φ hm hr large
    exact ⟨φ,hm,.flat w⟩

end Ricci5.Kummer.CapHeat
