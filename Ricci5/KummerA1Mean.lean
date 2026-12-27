import Ricci5.KummerA1Directions

/-! # Spatial and temporal line estimates inside a convex neighbourhood -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

def path (z y : Y) (u : ℝ) := line z (y-z) u

variable {D : Set Y} {z y : Y} {F : Scalar} {C : ℝ}

theorem path_eq (z y : Y) (u : ℝ) : path z y u = (1-u) • z + u • y := by
  rw [path,line,smul_sub,sub_smul,one_smul]
  abel

theorem path_in (v : Convex ℝ D) (x : z ∈ D) (l : y ∈ D) {u : ℝ} (e : u ∈ Icc (0:ℝ) 1) :
    path z y u ∈ D := by
  rw [path_eq]
  exact v x l (sub_nonneg.mpr e.2) e.1 (sub_add_cancel _ _)

theorem path_norm (z y : Y) {u : ℝ} (e : u ∈ Icc (0:ℝ) 1) :
    ‖(path z y u).2-z.2‖ ≤ ‖y.2-z.2‖ := by
  change ‖z.2+u • (y.2-z.2)-z.2‖ ≤ _
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg e.1]
  exact mul_le_of_le_one_left (norm_nonneg _) e.2

theorem path_time (z y : Y) (u : ℝ) (j : y.1=z.1) : (path z y u).1 = z.1 := by
  simp [path,line,j]

theorem Smooth.mean (f : Smooth D F) (v : Convex ℝ D) (x : z ∈ D) (l : y ∈ D)
    (p : ∀ u ∈ Icc (0:ℝ) 1, |fderiv ℝ F (path z y u) (y-z)| ≤ C) :
    |F y-F z| ≤ C := by
  have t := segment (z:=z) (v:=y-z) f (fun _ e => path_in v x l e) p
  rwa [add_sub_cancel] at t

theorem Smooth.space (f : Smooth D F) (v : Convex ℝ D) (x : z ∈ D) (l : y ∈ D)
    (q : y.1=z.1) (p : ∀ u ∈ Icc (0:ℝ) 1, ∀ i, |X i F (path z y u)| ≤ C) :
    |F y-F z| ≤ 5*C * ‖y.2-z.2‖ := by
  apply f.mean v x l
  intro u e
  have h : y-z = (0,y.2-z.2) := by apply Prod.ext <;> simp [q]
  rw [h]
  exact spatial_bound (p u e) _

theorem Smooth.time (f : Smooth D F) (v : Convex ℝ D) (x : z ∈ D) (l : y ∈ D)
    (q : y.2=z.2) (p : ∀ u ∈ Icc (0:ℝ) 1, |Dt F (path z y u)| ≤ C) :
    |F y-F z| ≤ C * |y.1-z.1| := by
  apply f.mean v x l
  intro u e
  have h : y-z = (y.1-z.1) • dir none := by apply Prod.ext <;> simp [q,dir]
  rw [h,map_smul,smul_eq_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (p u e) (abs_nonneg _)

end Ricci5.Kummer.AxisChart
