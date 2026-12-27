import Ricci5.EguchiHansonObservedNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Alternative compactness data for the weighted estimate. A limit with
a finite initial face is controlled by comparison. An ancient core is
supplied by entrywise metric and tensor convergence and the four blocks. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.CapHeat
open Ricci5.EguchiHanson.Link

inductive CoreExtraction (v : ℕ → ℝ) : Prop
  | initial {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
      (u : Profile X E) {s c B : ℝ} (hc : 0≤c) (ht : s≤0) (hB : 0≤B)
      (sol : CoreSubsolution (fun t z x => ‖u t z x‖^2) s 0 c B)
      (z : ℝ) (x : X) (b : ℝ) (lim : Tendsto v atTop (𝓝 (b*‖u 0 z x‖))) :
      CoreExtraction v
  | ancient {h1 : (0:ℝ)<1} {c z : ℝ} {b : AncientBlocks h1 c z}
      (hc : 0<c) (m : b.Mark) {G A : ℕ → MetricMatrix} {g : MetricMatrix}
      (hg : g.det≠0) (gLim : ∀ i j, Tendsto (fun n => G n i j) atTop (𝓝 (g i j)))
      (aLim : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (m.matrix i j)))
      {d : ℕ → ℝ} {r : ℝ} (ratio : Tendsto d atTop (𝓝 r))
      (rep : ∀ n, v n=d n*LocalMetric.covariantNorm 2 (G n) (fun I => A n (I 0) (I 1))) :
      CoreExtraction v

theorem CoreExtraction.observe {v : ℕ → ℝ} (h : CoreExtraction v) : Observation v := by
  cases h with
  | initial u hc ht hB sol z x b lim =>
    exact .limit _ b (.coreInitial u hc ht hB sol z x) lim
  | ancient hc m hg gLim aLim ratio rep =>
    rw [funext rep]
    exact m.from_entries hc hg gLim aLim ratio

structure ExtractedCharts (v : ℕ → ℝ) where
  a : ℕ → ℝ
  r : ℕ → ℝ
  positive : ∀ k, 0<a k
  inner : ∀ k, a k≤r k
  outer : ∀ k, r k≤1
  shrink : Tendsto a atTop (𝓝 0)
  core : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (r ∘ φ) atTop (𝓝 0) →
    ∀ L : ℝ, 1≤L → Tendsto (fun k => r (φ k)/a (φ k)) atTop (𝓝 L) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ CoreExtraction (v ∘ (φ ∘ ψ))
  neck : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (r ∘ φ) atTop (𝓝 0) →
    Tendsto (fun k => r (φ k)/a (φ k)) atTop atTop →
    Nonempty (FlatHeat.FlatWitness (v ∘ φ))
  edge : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ ρ : ℝ, 0<ρ →
    Tendsto (r ∘ φ) atTop (𝓝 ρ) → Tendsto (fun k => a (φ k)/r (φ k)) atTop (𝓝 0) →
    Nonempty (FlatHeat.FlatWitness (v ∘ φ))

def ExtractedCharts.charts {v : ℕ → ℝ} (h : ExtractedCharts v) : RescaledCharts v where
  a := h.a
  r := h.r
  positive := h.positive
  inner := h.inner
  outer := h.outer
  shrink := h.shrink
  neck := h.neck
  edge := h.edge
  core φ m t L u l := by
    obtain ⟨ψ,p,w⟩ := h.core φ m t L u l
    exact ⟨ψ,p,w.observe⟩

end Ricci5.Kummer.CapHeat
