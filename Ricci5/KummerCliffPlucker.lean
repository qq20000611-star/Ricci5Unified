import Ricci5.KummerCliffComponent

/-! # The Plücker obstruction to bounded ambient curvature along a hypersurface -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric
open scoped Matrix
variable {z r : ℝ} {g h : MetricField} {x : Space5}
  {F : Space5 → Space5} {A B : Space4 → Mat4}

abbrev PairForm := Fin 4 → Fin 4 → ℝ

def plucker (b : PairForm) := b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2

def image (A : Space4 → Mat4) : PairForm := fun i j => lowered A 0 i j 0 1

def chartPoint (z : ℝ) : Space5 := insertSlice z 0

def rescaled (z r : ℝ) (g : MetricField) (p : Space4) : Mat4 :=
  (r^2)⁻¹ • axisPull 0 (weights r) (induced g z) p

def area (A : Space4 → Mat4) (i j : Fin 4) : ℝ :=
  A 0 i i * A 0 j j * A 0 0 0 * A 0 1 1

def minor (r : ℝ) (u v : Space4) : PairForm :=
  fun i j => (r^2)⁻¹ * weights r i * weights r j * (u i * v j - v i * u j)

theorem decomposable (r : ℝ) (u v : Space4) : plucker (minor r u v) = 0 := by
  unfold plucker minor
  ring

theorem lowered_homothety (A : Space4 → Mat4) (k : r ≠ 0) (i j : Fin 4) :
    image (fun x => r • A x) i j = r * image A i j := by
  simp only [image,lowered,Matrix.smul_apply,smul_eq_mul,riemann_scale A k,mul_assoc,Finset.mul_sum]

theorem origin (r : ℝ) : axisMap 0 (weights r) 0 = 0 := by
  funext i
  simp [axisMap]

theorem rescaled_entry (z r : ℝ) (g : MetricField) (i j : Fin 4) :
    rescaled z r g 0 i j = (r^2)⁻¹ * (weights r i * weights r j *
      g (chartPoint z) i.succ j.succ) := by
  rw [rescaled,axisPull,origin]
  rfl

theorem scaled_image (d : RegularAt g (chartPoint z)) (k : 0 < r) (i j : Fin 4) :
    image (rescaled z r g) i j =
      (r^2)⁻¹ * weights r i * weights r j * lowered g (chartPoint z) i.succ j.succ
          (0:Fin 4).succ (1:Fin 4).succ +
        minor r (secondForm g (chartPoint z) 0) (secondForm g (chartPoint z) 1) i j := by
  have m : RegularAt (induced g z) (axisMap 0 (weights r) 0) := by
    rw [origin]; exact d.induced
  have u (a : Fin 4) : weights r a ≠ 0 := by fin_cases a <;> simp [weights,k.ne']
  unfold rescaled
  rw [lowered_homothety _ (inv_ne_zero (pow_ne_zero _ k.ne')),image,
    lowered_axisPull m u,origin,gauss_lowered d]
  simp only [minor,show weights r 0 = 1 from rfl,show weights r 1 = 1 from rfl,chartPoint]
  ring

structure Approx (A : Space4 → Mat4) (K : ℝ) (b : PairForm) : Prop where
  zero : plucker b = 0
  estimates : ∀ i j, (image A i j - b i j) ^ 2 ≤ K ^ 2 * area A i j

theorem approximate (d : RegularAt g (chartPoint z)) (k : 0 < r) :
    ∃ b, Approx (rescaled z r g) (r^2 * riemannNorm g (chartPoint z)) b := by
  refine ⟨_,decomposable r (secondForm g (chartPoint z) 0) (secondForm g (chartPoint z) 1),?_⟩
  intro i j
  rw [scaled_image d k,add_sub_cancel_right,mul_pow]
  refine (mul_le_mul_of_nonneg_left (curvature_component d i.succ j.succ (0:Fin 4).succ
    (1:Fin 4).succ) (sq_nonneg _)).trans (le_of_eq ?_)
  simp only [area,rescaled_entry,show weights r 0 = 1 from rfl,show weights r 1 = 1 from rfl]
  field_simp

end Ricci5.Cliff
