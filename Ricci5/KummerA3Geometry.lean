import Ricci5.KummerA3CoreCharts
import Ricci5.KummerA3FlatCharts
import Ricci5.KummerA3Scales

/-! # Geometric hypotheses and selection of the actual three radial regimes -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

variable {A P D : ℕ → Type*} {s : Scales A}
structure Sites (s : Scales A) (P : ℕ → Type*) where
  base : ∀ n, P n → A n
  r : ∀ n, P n → ℝ
  lower : ∀ n x, 0 ≤ r n x
  upper : ∀ n x, r n x ≤ s.R n (base n x)

namespace Sites
variable (a : Sites s P)

def inner (n : ℕ) (x : P n) := a.r n x / s.a n (a.base n x)
def outer (n : ℕ) (x : P n) := a.r n x / s.R n (a.base n x)
def weight (n : ℕ) (x : P n) := s.ω n (a.base n x) (a.r n x)

theorem positive (n x) : 0 < a.weight n x := s.positive _ _ (a.lower n x)

theorem range (n x) : a.outer n x ∈ Icc (0:ℝ) 1 := by
  have h := (s.radii n (a.base n x)).2.2.1
  exact ⟨div_nonneg (a.lower n x) h.le,(div_le_one h).mpr (a.upper n x)⟩

/-- On bounded sequences of r/a the outer face escapes. -/
theorem inner_small {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (x : ∀ k, P (m k))
    {K : ℝ} (hK : ∀ k, a.inner (m k) (x k) ≤ K) :
    Tendsto (fun k => a.outer (m k) (x k)) atTop (𝓝 0) := by
  have l : Tendsto (fun k => K * s.separated (m k)) atTop (𝓝 0) := by
    simpa using! (s.separates.comp hm).const_mul K
  apply squeeze_zero (fun k => (a.range _ _).1) _ l
  intro k
  let n := m k
  let v := x k
  let y := a.base n v
  have hp := s.pos n y
  obtain ⟨hi,hir,hr,_⟩ := s.radii n y
  have nn : 0 ≤ a.inner n v := div_nonneg (a.lower _ _) hp.le
  calc
    _ = a.inner n v * (s.a n y / s.R n y) := by
      change a.r n v / s.R n y = a.r n v / s.a n y * _
      field_simp
    _ ≤ K * s.separated n := mul_le_mul (hK k)
      ((div_le_div_of_nonneg_left hp.le hi hir).trans (s.thin n y))
      (div_pos hp hr).le (nn.trans (hK k))

/-- Local geometry is chosen before any sequence of unit sections. A
    further subsequence is allowed in all three geometric hypotheses. -/
structure Charts (m : ℕ → ℕ) (x : ∀ k, P (m k)) (p : Probe D) : Prop where
  core : ∀ φ : ℕ → ℕ, StrictMono φ →
    (∃ K, ∀ k, a.inner (m (φ k)) (x (φ k)) ≤ K) →
    Tendsto (fun k => a.outer (m (φ k)) (x (φ k))) atTop (𝓝 0) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Core.Comparison (p.sub (φ ∘ ψ)) s.σ
  neck : ∀ φ : ℕ → ℕ, StrictMono φ →
    Tendsto (fun k => a.inner (m (φ k)) (x (φ k))) atTop atTop →
    Tendsto (fun k => a.outer (m (φ k)) (x (φ k))) atTop (𝓝 0) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Flat.Comparison (p.sub (φ ∘ ψ)) s.σ false
  edge : ∀ φ : ℕ → ℕ, StrictMono φ →
    Tendsto (fun k => a.inner (m (φ k)) (x (φ k))) atTop atTop →
    ∀ ρ, 0 < ρ → Tendsto (fun k => a.outer (m (φ k)) (x (φ k))) atTop (𝓝 ρ) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Flat.Comparison (p.sub (φ ∘ ψ)) s.σ true

variable {a}
theorem Charts.vanish {m : ℕ → ℕ} {x : ∀ k, P (m k)} {p : Probe D}
    (q : a.Charts m x p) (hm : Tendsto m atTop atTop) : p.Vanish := by
  by_cases large : Tendsto (fun k => a.inner (m k) (x k)) atTop atTop
  · obtain ⟨ρ,hρ,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq (fun k => a.range (m k) (x k))
    rcases (show 0 ≤ ρ from hρ.1).eq_or_lt with eq|pos
    · subst ρ
      obtain ⟨ψ,hψ,b⟩ := q.neck φ hφ (large.comp hφ.tendsto_atTop) lim
      exact Probe.Vanish.of_sub (hφ.comp hψ) (b.vanish s.range.1 s.range.2)
    · obtain ⟨ψ,hψ,b⟩ := q.edge φ hφ (large.comp hφ.tendsto_atTop) ρ pos lim
      exact Probe.Vanish.of_sub (hφ.comp hψ) (b.vanish s.range.1 s.range.2)
  · rw [tendsto_atTop] at large
    obtain ⟨K,hK⟩ := not_forall.mp large
    have freq : ∃ᶠ k in atTop, a.inner (m k) (x k) ≤ K :=
      (show ∃ᶠ k in atTop, ¬ K ≤ a.inner (m k) (x k) from by
        simpa only [Filter.Frequently,not_not] using hK).mono fun _ h => le_of_not_ge h
    obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop freq
    have small := a.inner_small (hm.comp hφ.tendsto_atTop) (fun k => x (φ k)) h
    obtain ⟨ψ,hψ,b⟩ := q.core φ hφ ⟨K,h⟩ small
    exact Probe.Vanish.of_sub (hφ.comp hψ) (b.vanish s.range.1)

end Sites
end Ricci5.Kummer.MovingCap
