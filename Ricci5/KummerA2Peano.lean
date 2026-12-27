import Ricci5.KummerA2Annular

/-! # A uniform parabolic Peano remainder through degree three -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

/-- Vanishing of the order-three Peano polynomial and the corresponding
remainders after every derivative of degree at most two. -/
def Peano (T : ℝ) (V : Tower) (z : Y) :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ y ∈ slab T, ∀ h : ℝ, 0 < h → h < δ → Near z y h →
    ∀ w : Word, degree w ≤ 2 → |V w y| ≤ ε * h^(3 - degree w)

variable {r : Radius} {T a θ M B : ℝ} {F : Field} {z y : Y} {w : Word}

namespace Weighted
variable (f : Weighted r T a θ M F) (d : 0 < B) (k : T ≤ B^2)
include f d k

theorem pointwise (t : y ∈ slab T) (j : degree w ≤ 2) :
    |rest r B F w y| ≤ annularCost B a θ * M * (r.ρ y.2)^(3+θ-degree w) := by
  rcases (r.nn y.2).eq_or_lt with l|l
  · rw [f.rest_axis d (show y ∈ r.axis from l.symm) (t.2.trans k) w,abs_zero]
    exact mul_nonneg (mul_nonneg (f.exp.price B).le f.nn) (Real.rpow_nonneg (r.nn _) _)
  exact (f.annular d k y l).sup w j y ⟨t,Near.refl _ (by positivity)⟩

theorem axisBound (x : z ∈ r.axis) (t : y ∈ slab T) {h : ℝ} (l : 0 < h)
    (v : Near z y h) (j : degree w ≤ 2) :
    |rest r B F w y| ≤ annularCost B a θ*M*h^θ*h^(3-degree w) := by
  have q : 0 < 3+θ-(degree w:ℝ) := by
    linarith [f.exp.source,show (degree w:ℝ) ≤ 2 by exact_mod_cast j]
  have m := mul_nonneg (f.exp.price B).le f.nn
  apply (f.pointwise d k t j).trans
  rw [mul_assoc (annularCost _ _ _*M),←Real.rpow_natCast,
    ←Real.rpow_add l,Nat.cast_sub (show degree w ≤ 3 by omega),Nat.cast_ofNat,
    show θ+(3-degree w:ℝ) = 3+θ-degree w by ring]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (r.nn _) (r.from_axis x v) q.le) m

theorem peano (x : z ∈ r.axis) : Peano T (rest r B F) z := by
  intro ε g
  obtain ⟨δ,p,e⟩ := small_modulus f.exp.theta.pos (annularCost B a θ*M) g
  refine ⟨δ,p,fun y t h l b v w j => ?_⟩
  exact (f.axisBound d k x t l v j).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow l.le b.le f.exp.theta.pos.le)
      (mul_nonneg (f.exp.price B).le f.nn)).trans e.le) (by positivity))
end Weighted

end Ricci5.Kummer.AxisHeat
