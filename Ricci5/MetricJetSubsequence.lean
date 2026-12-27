import Ricci5.CurvatureJets

/-! Metric convergence at arbitrary moving points persists on every
subsequence. Fill the gaps in a sparse sequence by its limit point. -/
noncomputable section
open Filter Topology Function
namespace Ricci5

theorem strictMono_fill_limit {X : Type*} [TopologicalSpace X]
    {φ : ℕ → ℕ} (hm : StrictMono φ) {x : ℕ → X} {p : X} (hx : Tendsto x atTop (𝓝 p)) :
    ∃ y : ℕ → X, Tendsto y atTop (𝓝 p) ∧ y ∘ φ = x := by
  classical
  let y (n : ℕ) := if h : ∃ k, φ k = n then x h.choose else p
  refine ⟨y,?_,?_⟩
  · intro s hs
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hx.eventually hs)
    apply eventually_atTop.mpr
    refine ⟨φ N,fun n hn => ?_⟩
    change y n ∈ s
    unfold y
    split
    next h =>
      apply hN
      exact hm.le_iff_le.mp (hn.trans h.choose_spec.ge)
    next => exact mem_of_mem_nhds hs
  · funext n
    have h : ∃ k, φ k = φ n := ⟨n,rfl⟩
    simp only [comp_apply,y,dif_pos h,hm.injective h.choose_spec]

variable {d : ℕ} {x : ℕ → CoordinateSpace d} {p : CoordinateSpace d}
  {A : ℕ → CoordinateSpace d → CoordinateMatrix d} {g : CoordinateSpace d → CoordinateMatrix d}
  {φ : ℕ → ℕ}

theorem FirstJetLimit.subseq {u : ℕ → CoordinateSpace d → ℝ} {v : CoordinateSpace d → ℝ}
    (h : FirstJetLimit atTop x p u v) (hm : StrictMono φ) :
    FirstJetLimit atTop (x ∘ φ) p (u ∘ φ) v :=
  ⟨h.value.comp hm.tendsto_atTop,hm.tendsto_atTop.eventually h.diff,h.limit_diff,
    fun k => (h.partial_limit k).comp hm.tendsto_atTop⟩

theorem MetricTwoJetLimit.subseq (h : MetricTwoJetLimit atTop x p A g) (hm : StrictMono φ) :
    MetricTwoJetLimit atTop (x ∘ φ) p (A ∘ φ) g :=
  ⟨fun i j => (h.entries i j).subseq hm,fun k i j => (h.derivatives k i j).subseq hm⟩

theorem MetricTwoJetLimit.moving_subseq
    (h : ∀ y, Tendsto y atTop (𝓝 p) → MetricTwoJetLimit atTop y p A g)
    (hm : StrictMono φ) (hx : Tendsto x atTop (𝓝 p)) :
    MetricTwoJetLimit atTop x p (A ∘ φ) g := by
  obtain ⟨y,hy,rfl⟩ := strictMono_fill_limit hm hx
  exact (h y hy).subseq hm

end Ricci5
