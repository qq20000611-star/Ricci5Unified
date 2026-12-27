import Ricci5.KummerScalarFlowStrong

/-! # The differential Bianchi identity as a matrix commutator -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.ScalarFlow

open LocalMetric LocalMetric.ShiftedSlice
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
local notation "R₀" => curvatureMatrix
local notation "C₀" => connectionMatrix
variable {g f h : MetricField} {x : Space5} {i j k l a b : Index5}

def adj (g H : MetricField) (x : Space5) (a : Index5) :=
  matD H a x + C₀ g a x * H x - H x * C₀ g a x

def side (g : MetricField) (x : Space5) (a i j : Index5) :=
  ∑ l, Γ g x l a i • R₀ g l j x

def full (g : MetricField) (x : Space5) (a i j : Index5) :=
  adj g (R₀ g i j) x a - side g x a i j + side g x a j i

namespace Strong
variable (r : Strong g x)
include r

theorem derivative (a i j : Index5) :
    matD (R₀ g i j) a x =
      matD (matD (C₀ g j) i) a x - matD (matD (C₀ g i) j) a x +
      (matD (C₀ g i) a x * C₀ g j x + C₀ g i x * matD (C₀ g j) a x) -
      (matD (C₀ g j) a x * C₀ g i x + C₀ g j x * matD (C₀ g i) a x) := by
  have v := c_diff r.toRegularAt
  rw [show R₀ g i j = _ from funext (curvatureMatrix_formula g i j),
    d_sub ((subtract (r.dd j i) (r.dd i j)).add ((v i).mul (v j))) ((v j).mul (v i)),
    matD_add (subtract (r.dd j i) (r.dd i j)) ((v i).mul (v j)),d_sub (r.dd j i) (r.dd i j),
    matD_mul (v i) (v j),matD_mul (v j) (v i)]

theorem cyclic (a i j : Index5) :
    adj g (R₀ g i j) x a + adj g (R₀ g j a) x i + adj g (R₀ g a i) x j = 0 := by
  simp only [adj,r.derivative,curvatureMatrix_formula,r.mixed a i j,
    r.mixed i j a,r.mixed j a i,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_assoc]
  abel

theorem symmetry (a i j : Index5) : side g x a i j = side g x i a j := by
  simp only [side,fun l => christoffel_symm r.toRegularAt l a i]

theorem bianchi (a i j : Index5) :
    full g x a i j + full g x i j a + full g x j a i = 0 := by
  rw [full,full,full,r.symmetry a j i,r.symmetry i a j,r.symmetry j i a]
  convert r.cyclic a i j using 1
  abel

end Strong

end Ricci5.ScalarFlow
