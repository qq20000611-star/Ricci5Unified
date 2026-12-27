import Ricci5.KummerA1Seed

/-! # Pullback components and arclength normalization -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}


def substitute (G : MF Ix) (φ : Position) : MF Ix :=
  fun i j => G i j ∘ lift φ

def pulled (G : MF Ix) (φ : Position) := mm (mm (trp (jac φ)) (substitute G φ)) (jac φ)

@[simp] theorem mat_substitute (G : MF Ix) (φ : Position) (z : Y) :
    mat (substitute G φ) z = mat G (lift φ z) := rfl

theorem mat_pulled (G : MF Ix) (φ : Position) (z : Y) :
    mat (pulled G φ) z =
      (mat (jac φ) z)ᵀ * mat G (lift φ z) * mat (jac φ) z := rfl

theorem pulled_eq (G : MF Ix) (φ : Position) (i j : Ix) (z : Y) :
    pulled G φ i j z = form (mat G (lift φ z)) (fun k => jac φ k i z) (fun k => jac φ k j z) :=
  form_columns (mat G (lift φ z)) (mat (jac φ) z) (mat (jac φ) z) i j

theorem Seed.length (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) :
    X 0 Z z * (G 0 0 (lift (axMap Z) z) * X 0 Z z) = 1 := by
  let b := lift (axMap Z) z
  have d : 0 < G 0 0 b := (h.axes.ambient.lower.diag 0).pos (h.axes.arc.maps e)
  have v : X 0 Z z = (Real.sqrt (G 0 0 b))⁻¹ := h.axes.arc.dx e
  rw [v,mul_left_comm,←sq,inv_pow,Real.sq_sqrt d.le]
  exact mul_inv_cancel₀ d.ne'

theorem Seed.cross_z (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) (i : N) :
    G 0 i.succ (lift (axMap Z) z) = 0 := by
  have j := h.axes.ambient.iso.cross i.succ_ne_zero (h.axes.arc.maps e)
  rwa [fixed_point] at j

theorem Seed.cross_n (h : Seed S T R L a G Z A φ) (e : z ∈ cyl S T L) (i : N) :
    G i.succ 0 (lift (axMap Z) z) = 0 := by
  have j := h.axes.ambient.iso.cross' i.succ_ne_zero (h.axes.arc.maps e)
  rwa [fixed_point] at j

end Ricci5.Kummer.AxisChart
