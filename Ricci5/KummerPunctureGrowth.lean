import Ricci5.KummerPunctureAncient

/-! # Polynomial growth follows from the radial gauge and the transverse weights -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Puncture

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder Outer
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

open AtlasHeat
variable {n m : ℕ} {c d a : ℝ}

variable {p : Ultrafilter I} {β : ℝ}

theorem Bounds.mono (h : Bounds F z M) (b : M ≤ C) : Bounds F z C := by
  have g (i : ℕ) : M * (radius 0 z ^ i)⁻¹ ≤ C * (radius 0 z ^ i)⁻¹ :=
    mul_le_mul_of_nonneg_right b (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
  exact ⟨h.value.trans (g _),fun i => (h.first i).trans (g _),
    fun i => (h.second i).trans (g _),h.time.trans (g _)⟩

theorem Bounds.via (h : Bounds F z (M*(d+Outer.gauge z)^(c+1)))
    (a : 0 ≤ M) (b : 0 ≤ d) (g : 0 ≤ c+1) (k : c+1 ≤ n) :
    Bounds F z (M * (d+1)^(c+1) * size z ^ n) := by
  have v := size_pos z
  have e : d+Outer.gauge z ≤ (d+1)*size z := by nlinarith [gauge_le z,size_one z]
  have u := Real.rpow_le_rpow (add_nonneg b (Outer.gauge_nonneg z)) e g
  rw [Real.mul_rpow (by positivity) v.le] at u
  have t : size z^(c+1) ≤ size z^n :=
    (Real.rpow_le_rpow_of_exponent_le (size_one z) k).trans_eq (Real.rpow_natCast _ n)
  apply h.mono
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left t (by positivity))) a

theorem bounds_limit (q : Convergence p f z) {m : I → ℝ} (a : Tendsto m p (𝓝 M))
    (b : ∀ᶠ i in p, Bounds (f i) z (m i)) : Bounds (limit p f) z M :=
  ⟨le_of_tendsto_of_tendsto q.value.abs (a.mul_const _) (b.mono fun _ t => t.value),
    fun i => le_of_tendsto_of_tendsto (q.first i).abs (a.mul_const _) (b.mono fun _ t => t.first i),
    fun i => le_of_tendsto_of_tendsto (q.d2 i i).abs (a.mul_const _) (b.mono fun _ t => t.second i),
    le_of_tendsto_of_tendsto q.time.abs (a.mul_const _) (b.mono fun _ t => t.time)⟩

end Ricci5.Puncture
