import Ricci5.KummerA2Exterior

/-! # Two global bounds on the extended source at a single source time -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Weighted (r : Radius) (T a θ M : ℝ) (F : Field) : Prop where
  exp : Gap a θ
  rough : Rough T a M F
  point : ∀ z : Y, |F z| ≤ M * (r.ρ z.2)^(1+θ)
  pair : ∀ ⦃z⦄, z ∈ slab T → ∀ ⦃y⦄, y ∈ slab T → ∀ ⦃h⦄, 0 < h → Near z y h →
    |F y-F z| ≤ M * (r.ρ z.2+h)^(1+θ-a) * h^a

variable {r : Radius} {s : Collar} {T a θ M : ℝ} {F : Field}

theorem Tail.weighted (f : Tail r s T a θ M F) :
    Weighted r T a θ (exteriorCost r s a θ*M) (extend T F) := by
  have m := f.nn
  have p := pair_le_exterior r s a θ
  have u := exterior_pos r s a θ
  refine ⟨f.exp,f.rough,?_,?_⟩
  · intro z
    have b := r.nn z.2
    by_cases j : z ∈ slab T
    · rw [ext_eq _ j]
      exact (f.center j).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((wall_pair _ _ _).trans p) m) (by positivity))
    rw [ext_out _ j,abs_zero]
    positivity
  · intro z x y t h d j
    rw [ext_eq _ x,ext_eq _ t]
    have b := r.nn z.2
    exact (f.pair x t d j).trans (by gcongr)

namespace Weighted
variable (f : Weighted r T a θ M F)
include f

theorem nn : 0 ≤ M := f.rough.nn
theorem zero {z : Y} (x : z ∈ r.axis) : F z = 0 := by
  have h := f.point z
  rw [show r.ρ z.2 = 0 from x,Real.zero_rpow f.exp.source.ne',mul_zero] at h
  exact abs_nonpos_iff.mp h

theorem frozen_pair {b : ℝ} (d : 0 < b) (z y : Y) :
    |sample b F z y - sample b (freeze F z.2) z y| ≤
      M * (r.ρ z.2+b*size y)^(1+θ-a) * (b*size y)^a := by
  have u := mul_pos d (size_pos y)
  change |F (z-δ b y)-F ((z-δ b y).1,z.2)| ≤ _
  by_cases x : z-δ b y ∈ slab T
  · exact f.pair (z:=((z-δ b y).1,z.2)) x x u (sample_pair d z y)
  rw [f.rough.off _ x,f.rough.off ((z-δ b y).1,z.2) x,sub_zero,abs_zero]
  have := f.nn
  have := r.nn z.2
  positivity
end Weighted

end Ricci5.Kummer.AxisHeat
