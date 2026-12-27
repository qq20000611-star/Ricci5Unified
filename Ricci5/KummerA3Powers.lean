import Ricci5.KummerA3Physical

/-! # The five distinct normalization powers in a projected row -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory Ricci5.PeriodMoments
open scoped RealInnerProductSpace
variable {U E : Type*} [MeasurableSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α σ K F W : ℝ} {b : Box} {S : Set AxialPoint} {f : AxialPoint → ℝ}
namespace Pair
variable {j : ℕ}

theorem data (p : Pair U E b α K (b.radius j) (1/(b.radius j)^4)
    (b.A * b.decay σ j * F / (b.radius j)^2) f) (hk : 0 ≤ K) (hf : 0 ≤ F) :
    Piece (U:=U) (E:=E) b.domain α K 1 (ratio σ^j * F) (b.rescale f) := by
  have ha := b.pos
  have hA := b.amplitude
  have hr := b.radius_pos j
  have ht := ratio_pos σ
  refine p.normalized hk hr (m:=1) (n:=b.a^2/b.A) zero_le_one (by positivity)
    (one_mul _) (by simp) ?_
  rw [b.dyadic]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (b.size j) 2)
    hf]

theorem time (p : Pair U E b α K (b.radius j) (1/((b.radius j)^4*b.L^2))
    (b.A * b.decay σ j * W) f) (hk : 0 ≤ K) :
    Piece (U:=U) (E:=E) b.domain α K ((b.a/b.L)^2) (ratio σ^j * W) (b.rescale f) := by
  have ha := b.pos
  have hl := ha.trans_le b.regular
  have hA := b.amplitude
  have hr := b.radius_pos j
  exact p.normalized hk hr (m:=b.a^2) (n:=1/b.A) (by positivity) (by positivity)
    (by field_simp) (by field_simp; exact le_rfl) (by rw [b.dyadic]; field_simp; exact le_rfl)

theorem mixed (p : Pair U E b α K (b.radius j) (1/((b.radius j)^4*b.L))
    (b.A * b.decay σ j * W / b.radius j) f) (hk : 0 ≤ K) (hw : 0 ≤ W) :
    Piece (U:=U) (E:=E) b.domain α K (b.a/b.L) (ratio σ^j * W) (b.rescale f) := by
  have ha := b.pos
  have hl := ha.trans_le b.regular
  have hA := b.amplitude
  have hr := b.radius_pos j
  have ht := ratio_pos σ
  refine p.normalized hk hr (m:=b.a) (n:=b.a/b.A) ha.le (by positivity)
    (by field_simp) (by field_simp; exact le_rfl) ?_
  rw [b.dyadic]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (b.size j) hw]

theorem geometry {d : ℝ} (p : Pair U E b α K (b.radius j) d
    (b.A * b.decay σ j * W) f) (hk : 0 ≤ K) :
    Piece (U:=U) (E:=E) b.domain α K (b.a^2 * (b.radius j)^4*d)
      (ratio σ^j * W) (b.rescale f) := by
  have hA := b.amplitude
  have hr := b.radius_pos j
  exact p.normalized hk hr (m:=b.a^2) (n:=1/b.A) (sq_nonneg _) (by positivity)
    (by field_simp) (by field_simp; exact le_rfl) (by rw [b.dyadic]; field_simp; exact le_rfl)

theorem edge (p : Pair U E b α K b.R (1/b.R^6)
    (b.A * (b.a/b.R)^σ * W) f) (hk : 0 ≤ K) :
    Piece (U:=U) (E:=E) b.domain α K ((b.a/b.R)^2) ((b.a/b.R)^σ * W) (b.rescale f) := by
  have hA := b.amplitude
  have hr := b.pos.trans_le b.inside
  exact p.normalized hk hr (m:=b.a^2) (n:=1/b.A) (sq_nonneg _) (by positivity)
    (by field_simp) (by field_simp; exact le_rfl) (by field_simp; exact le_rfl)

end Pair
end Ricci5.Kummer.MovingCap
