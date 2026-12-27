import Ricci5.KummerA4ScaleLaw
import Ricci5.KummerA5CrossingLaw

/-! # All mirror estimates on one common late strip, uniformly in amplitude and correction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

/-- The exponents for the two minima are sharp. The count is on the circle. -/
structure LateProfile (d : Data p hz) (C N A t : ℝ) (e : Errors p (.pair z hz)) : Prop where
  local_estimate : ∀ c, (Pattern.pair z hz).atEvent c → ∀ x, |x-c| ≤ d.r →
    Growth p (corrected A e) c A d.m C (t,x)
  annulus : ∀ c, (Pattern.pair z hz).atEvent c → ∀ x, |x-c| ≤ d.r → d.D*par p t ≤ |x-c| →
    0 < corrected A e 0 .v (t,x)
  exterior : ∀ x ∈ away z d.r, 0 < corrected A e 0 .v (t,x)
  nonzero : ∀ x, 0 < mag (corrected A e) (t,x)
  minima : ∃ x, Minima p (corrected A e) A t d.floor N x
  census : Census A e t
  simple : ∀ x, corrected A e 0 .v (t,x) = 0 →
    corrected A e 0 .z (t,x) ≠ 0 ∧ corrected A e 1 .v (t,x) ≠ 0

structure MirrorLaws (d : Data p hz) : Prop where
  late : ∃ C N : ℝ, 0 < C ∧ 0 < N ∧ ∀ᶠ t in 𝓝[<] p.T, Safe d t ∧
    ∀ A : ℝ, 0 < A → ∀ e : Errors p (.pair z hz), ‖e‖ ≤ d.ε*A → LateProfile d C N A t e
  crossings : ∀ c, (Pattern.pair z hz).atEvent c → ∀ x ∈ rootsH p.a p.n,
    CrossingLaw p (.pair z hz) c x d.ε
  scales : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ → ScaleLaw d r

theorem Data.laws (d : Data p hz) : MirrorLaws d := by
  refine ⟨?_,fun _ a _ l => crossing_law a l d.pos.le,d.length_scale⟩
  obtain ⟨C,b⟩ := d.bounds
  obtain ⟨N,n,z⟩ := d.minima
  refine ⟨C,N,b.pos,n,?_⟩
  filter_upwards [d.safe,z,d.census,d.simple] with t i k g l
  refine ⟨i,?_⟩
  intro A a e w
  have h := i.toReady
  refine ⟨fun c u _ y => b.growth a w u h.mem h.time (h.fit y),?_,
    fun _ v => (mul_pos a d.pos).trans_le (h.exterior a w v),h.nonzero a w,
    k A a e w,g A a e w,l A a e w⟩
  intro c u x y v
  exact (mul_pos (mul_pos d.near.gap a) (pow_pos (p.ρ_pos c (u:=(t,x)) h.time) _)).trans_le
    (h.annulus a w u y v)

end Mirror

end Ricci5.Kummer.Terminal
