import Ricci5.KummerA1Parity

/-! # Reflection symmetry of both the metric and the inverse -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {G H P Q A : MF Ix} {D D' : Set Y} {k : ℕ} {a S T R : ℝ}
  {z y : Y} {i j l m : Ix} {F U : Scalar} {b c : ℝ}


def Isometric (D : Set Y) (G : MF Ix) :=
  ∀ i j, HasParity D (reflectSign i * reflectSign j) (G i j)

def twist (g : Matrix Ix Ix ℝ) : Matrix Ix Ix ℝ :=
  Matrix.of fun i j => (reflectSign i * reflectSign j) * g i j

theorem sign_middle (i j l : Ix) (b c : ℝ) :
    (reflectSign i*reflectSign j*b)*(reflectSign j*reflectSign l*c) =
      reflectSign i * reflectSign l * (b*c) := by
  linear_combination reflectSign i * reflectSign l * b * c * reflectSign_sq j

theorem twist_mul (g h : Matrix Ix Ix ℝ) : twist g * twist h = twist (g*h) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,twist,Matrix.of_apply,sign_middle,Finset.mul_sum]

@[simp] theorem twist_one : twist 1 = 1 := by
  apply Matrix.ext
  intro i j
  by_cases p : i=j
  · subst j; simp [twist]
  simp [twist,Matrix.one_apply,p]

theorem Isometric.mat_eq (v : Isometric D G) (e : z ∈ D) :
    mat G (mirror z) = twist (mat G z) := Matrix.ext fun i j => v i j z e

theorem Isometric.inv [OpenD D] (v : Isometric D G) (g : MetricData D a k G) :
    Isometric D (mi G) := by
  intro i j z e
  have h : (mat G (mirror z))⁻¹ = twist ((mat G z)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [v.mat_eq e,twist_mul,g.left e,twist_one]
  exact congrArg (fun A => A i j) h

theorem Isometric.restrict (v : Isometric D G) (p : D' ⊆ D) : Isometric D' G :=
  fun i j _ e => v i j _ (p e)

@[simp] theorem sign0 : reflectSign 0 = 1 := by simp [reflectSign]
theorem sign_ne_zero (n : i ≠ 0) : reflectSign i = -1 := by simp [reflectSign,n]
theorem Isometric.cross (v : Isometric (cyl S T R) G) (n : i ≠ 0) (e : z ∈ cyl S T R) :
    G 0 i (axis z) = 0 := by
  have h := v 0 i
  rw [sign0,sign_ne_zero n,one_mul] at h
  exact h.zero e
theorem Isometric.cross' (v : Isometric (cyl S T R) G) (n : i ≠ 0) (e : z ∈ cyl S T R) :
    G i 0 (axis z) = 0 := by
  have h := v i 0
  rw [sign0,sign_ne_zero n,mul_one] at h
  exact h.zero e

end Ricci5.Kummer.AxisChart
