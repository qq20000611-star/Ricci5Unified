import Ricci5.SliceHorizontalRicci

/-! Lie derivatives in the transported chart. A vector with an
arbitrary normal component contributes that component times the
axial strain. Its spatial derivatives in the normal direction
do not enter the tangential-tangential block. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.OrthogonalSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {N : CoordinateSpace (d+1) → ℝ} {x : CoordinateSpace (d+1)}

def lieMetric (g : CoordinateSpace d → CoordinateMatrix d)
    (V : CoordinateSpace d → CoordinateSpace d) (x : CoordinateSpace d)
    (i j : Fin d) :=
  ∑ k, (V x k*D (fun y => g y i j) k x +
    D (fun y => V y k) i x*g x k j + D (fun y => V y k) j x*g x i k)

def tangential (V : CoordinateSpace (d+1) → CoordinateSpace (d+1)) (z : ℝ)
    (p : CoordinateSpace d) (i : Fin d) := V (insertSlice z p) i.succ

namespace Block
variable {z : ℝ} {p : CoordinateSpace d} (h : Block g N (insertSlice z p))
include h

theorem lie_horizontal {V : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
    (r : ∀ i : Fin d, DifferentiableAt ℝ (fun y => V y i.succ) (insertSlice z p))
    (i j : Fin d) :
    let x := insertSlice z p
    lieMetric g V x i.succ j.succ =
      V x 0 * strain g x i j + lieMetric (induced g z) (tangential V z) p i j := by
  dsimp only
  have d₁ := (h.regular.smooth i.succ j.succ).differentiableAt (by norm_num)
  rw [lieMetric,lieMetric,Fin.sum_univ_succ,h.cross.self_of_nhds,h.reverse,mul_zero,
    mul_zero,add_zero,add_zero,strain]
  simp only [tangential,induced,tangents,submatrix_apply,partial_slice d₁,partial_slice (r _)]

end Block

variable {g : Space5 → MetricMatrix} {N : Space5 → ℝ} {z : ℝ} {p : CoordinateSpace 4}
  {V χ : Space5 → Space5}

def residual (g : Space5 → MetricMatrix) (dt : MetricMatrix)
    (V χ : Space5 → Space5) (x : Space5) (i j : Index5) :=
  dt i j+2*ricci g x i j-lieMetric g χ x i j-lieMetric g V x i j

theorem horizontal_residual (h : Block g N (insertSlice z p))
    (r : ∀ i : Fin 4, DifferentiableAt ℝ (fun y => V y i.succ) (insertSlice z p))
    (s : ∀ i : Fin 4, DifferentiableAt ℝ (fun y => χ y i.succ) (insertSlice z p))
    (vertical : χ (insertSlice z p) 0=0) (dt : MetricMatrix) (i j : Fin 4) :
    let x := insertSlice z p
    let m := induced g z
    let drift := trace (raised g x)/(2*N x^2)-D N 0 x/N x^3+V x 0
    residual g dt V χ x i.succ j.succ =
      (dt i.succ j.succ - lieMetric m (tangential χ z) p i j) -
        (D (fun y => strain g y i j) 0 x - square g x i j)/N x^2
        - drift*strain g x i j + 2*fibreRicci m p i j
        - 2*hessian m (fun y => N (insertSlice z y)) p i j/N x
        - lieMetric m (tangential V z) p i j := by
  dsimp only
  rw [residual,ricci_five h,h.lie_horizontal (V:=χ) s,h.lie_horizontal (V:=V) r,vertical]
  ring

end Ricci5.LocalMetric.OrthogonalSlice
