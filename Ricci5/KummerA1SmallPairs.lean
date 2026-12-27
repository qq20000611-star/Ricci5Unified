import Ricci5.KummerA1Mean

/-! # Only short pairs need an oscillation estimate for bounded data -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}


variable {C : ℝ}

theorem big_pair {x y h M : ℝ} (p : 0 < a) (b : 1 ≤ h) (c : 0 ≤ C) (m : 0 < M)
    (l : |x| ≤ M) (u : |y| ≤ M) : |x-y| ≤ (C+2*M)*h^a := by
  exact (abs_sub _ _).trans ((add_le_add l u).trans ((show M+M ≤ C+2*M by linarith).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow b p.le))))

theorem short_osc (p : 0 < a) (c : 0 ≤ C) (f : B D F)
    (e : ∀ ⦃z⦄, z ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ ⦃h⦄, 0 < h → h ≤ 1 → Near z y h →
      |F y-F z| ≤ C*h^a) : H D a F := by
  obtain ⟨M,m,j⟩ := f
  apply H.of_bound (C:=C+2*M)
  intro z x y u h l t
  rcases le_total h 1 with b|b
  · exact (e x u l b t).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact big_pair p b c m (j _ u) (j _ x)

theorem short_tick (p : Fraction a) (c : 0 ≤ C) (f : B D F)
    (e : ∀ ⦃z⦄, z ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ ⦃h⦄, 0 < h → h ≤ 1 → Near z y h →
      y.2=z.2 → |F y-F z| ≤ C*h^(1+a)) : Kt D a F := by
  obtain ⟨M,m,j⟩ := f
  apply Kt.of_bound (C:=C+2*M)
  intro z x y u h l t v
  rcases le_total h 1 with b|b
  · exact (e x u l b t v).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  exact big_pair p.next b c m (j _ u) (j _ x)

theorem small_one (p : Fraction a) {h : ℝ} (e : 0 < h) (l : h ≤ 1) : h ≤ h^a := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge e l p.lt.le

theorem small_two (p : Fraction a) {h : ℝ} (e : 0 < h) (l : h ≤ 1) : h^2 ≤ h^(1+a) := by
  simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge e l p.two.le

end Ricci5.Kummer.AxisChart
