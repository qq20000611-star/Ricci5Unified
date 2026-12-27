import Ricci5.KummerA1NormalizeChart

/-! # A lower Lipschitz estimate on convex spatial slices -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


def LowerDistance (D : Set Y) (φ : Position) (C : ℝ) : Prop :=
  ∀ z ∈ D, ∀ y ∈ D, y.1=z.1 → ‖y.2-z.2‖ ≤ C * ‖φ y-φ z‖

theorem RegularChart.adjusted_bound (h : RegularChart S T R L a G Z A φ)
    (p : Fraction a) : ∃ C, 0 < C ∧ ∀ z ∈ cyl S T L, ∀ y ∈ cyl S T L, y.1=z.1 →
      ∀ i, |adjusted φ i y-adjusted φ i z| ≤ C*‖φ y - φ z‖ := by
  obtain ⟨C,c,b⟩ := bdd_family (A:=fun k : Ix × Ix => mi (jac φ) k.1 k.2)
    (fun _ => (h.inverse p _ _).b)
  refine ⟨5*C,by positivity,fun z e y _ v i => ?_⟩
  have a : center y = center z := by rw [center,center,v]
  rw [adjusted,adjusted,a,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : Ix, C * ‖φ y-φ z‖)
  · refine Finset.sum_le_sum (fun j _ => ?_)
    rw [←mul_sub,abs_mul]
    exact mul_le_mul (b (i,j) _ (center_in e)) (coord_le (φ y-φ z) j)
      (abs_nonneg _) c.le
  simp [Ix,mul_assoc]

theorem RegularChart.lower_distance (h : RegularChart S T R L a G Z A φ)
    (p : Fraction a) (v : 0 < L) :
    ∃ r, 0 < r ∧ r ≤ L ∧ ∃ C, 0 < C ∧ LowerDistance (cyl S T r) φ C := by
  obtain ⟨r,d,u,b⟩ := small_radius (g:=fun k : Ix × Ix => X k.1 (deviation φ k.2))
    v (by norm_num : (0:ℝ) < 1/50) (fun _ => (h.deviation_reg p _).dx _)
  have q := h.restrict u
  obtain ⟨C,c,g⟩ := q.adjusted_bound p
  refine ⟨r,d,u,10*C,by positivity,fun z x y t e => ?_⟩
  have m : ∀ i, |(y.2-z.2) i| ≤ C*‖φ y-φ z‖ + 5*(1/50)*‖y.2-z.2‖ := by
    intro i
    have w := (q.deviation_reg p i).smooth.space (cyl_convex _ _ _) x t e (C:=1/50)
      (fun s l j => by
        have f := path_in (cyl_convex _ _ _) x t l
        have k := b (j,i) _ f
        rw [q.deviation_center p f j i,sub_zero] at k
        exact k)
    have k := g z x y t e i
    simp only [deviation,Pi.sub_apply,sp] at w
    change |y.2 i-z.2 i| ≤ _
    rw [abs_le] at k w ⊢
    constructor <;> linarith
  linarith [norm_by_parts (x:=y.2-z.2) m]

end Ricci5.Kummer.AxisChart
