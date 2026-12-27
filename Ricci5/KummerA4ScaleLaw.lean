import Ricci5.KummerA4Unit

/-! # The even length scale and the normalized backward unit cylinder -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

/-- All scales below the aperture threshold work simultaneously. For each
choice the upper amplitude bound is independent of time and of the correction. -/
structure ScaleLaw (d : Data p hz) (r : ℝ) : Prop where
  positive : 0 < r
  periodic : circle (scale p z r)
  even : reflected (scale p z r)
  compare : ∀ c, (Pattern.pair z hz).atEvent c → ∀ u ∈ p.strip, p.ρ c u ≤ 2*d.r →
    (r*d.m^2)*p.ρ c u ^ 2 ≤ scale p z r u ∧ scale p z r u ≤ r*p.ρ c u ^ 2
  exterior : ∀ S : Set ℝ, S ⊆ arc → IsClosed S →
    (∀ x ∈ S, ¬ (Pattern.pair z hz).atEvent x) →
      ∃ l : ℝ, 0 < l ∧ ∀ u ∈ p.strip, u.2 ∈ S → l ≤ scale p z r u
  cylinders : ∀ t, Safe d t → ∀ A : ℝ, 0 < A → ∀ e : Errors p (.pair z hz), ‖e‖ ≤ d.ε*A →
    ∀ x, Normalized p z r (corrected A e) (t,x)
  small : ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ t, d.Ready t → ∀ A, 0 < A → A ≤ A₀ →
    ∀ e : Errors p (.pair z hz), ‖e‖ ≤ d.ε*A → ∀ x,
      halfScale (corrected A e) (t,x) ≤ scale p z r (t,x)

theorem Data.length_scale (d : Data p hz) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ → ScaleLaw d r := by
  obtain ⟨C,b⟩ := d.bounds
  obtain ⟨r₀,i,g⟩ := aperture d b.pos
  refine ⟨_,i,fun r a l => ⟨a,scale_circ _ _ _,scale_even _ _ _,
    fun _ e _ s h => scale_event (d:=d) a e s h,?_,
    fun _ h _ k _ w => (g r a l).normalized b h k w,b.small_amplitude a⟩⟩
  intro S h k f
  apply scale_exterior p z a (isCompact_Icc.of_isClosed_subset k h)
  exact fun x j y => f x j ((q_zero hz (h j)).mp y)

end Mirror

end Ricci5.Kummer.Terminal
