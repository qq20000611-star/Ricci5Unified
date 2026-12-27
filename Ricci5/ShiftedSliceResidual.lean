import Ricci5.ShiftedSliceLie
import Ricci5.ShiftedSliceRicci

/-! Horizontal Lie derivatives and the shifted residual. No spatial
coordinate transport and no orthogonality hypothesis is needed. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

open OrthogonalSlice (lieMetric residual fibreRicci hessian)

theorem lie_horizontal (h : RegularAt g (insertSlice z p))
    {V : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
    (a : ∀ i, DifferentiableAt ℝ (fun y => V y i) (insertSlice z p)) (i j : Fin d) :
    let x := insertSlice z p
    lieMetric g V x i.succ j.succ =
      V x 0*S g x i j + lieMetric (induced g z) (projected g V z) p i j := by
  dsimp only
  have m (b : Fin d) : g (insertSlice z p) b.succ 0 =
      ∑ k, induced g z p b k*restrictedShift g z p k :=
    (congrFun (shift_lowers h.at_point) b).symm
  have n (b : Fin d) : g (insertSlice z p) 0 b.succ =
      ∑ k, induced g z p k b*restrictedShift g z p k := by
    rw [real_metric_symm h.at_point 0 b.succ,m]
    exact Finset.sum_congr rfl fun k _ => by rw [real_metric_symm h.induced.at_point b k]
  have y : D (fun q => induced g z q i j) =
      D (fun q => g (insertSlice z q) i.succ j.succ) := rfl
  have v (k) : projected g V z p k=
      V (insertSlice z p) k.succ+restrictedShift g z p k*V (insertSlice z p) 0 := rfl
  have r := (h.smooth i.succ j.succ).differentiableAt (by norm_num)
  rw [lieMetric,Fin.sum_univ_succ,S_eq h,axialStrain,lieShift,lieMetric,n,m]
  simp only [projected_d h a,v,y,partial_slice r,mul_sub,Finset.mul_sum]
  rw [add_assoc,add_assoc,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    sub_eq_add_neg,add_assoc,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold induced tangents
  simp only [Matrix.submatrix_apply]
  ring

theorem projected_vertical
    {χ : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
    (a : ∀ᶠ y in 𝓝 (insertSlice z p), χ y 0=0)
    (i j : Fin d) : lieMetric (induced g z) (projected g χ z) p i j =
      lieMetric (induced g z) (OrthogonalSlice.tangential χ z) p i j := by
  have w (k : Fin d) : (fun y => projected g χ z y k) =ᶠ[𝓝 p]
      (fun y => OrthogonalSlice.tangential χ z y k) := by
    filter_upwards [(insertSlice_smooth z).continuous.continuousAt.eventually a] with y r
    simp [projected,horizontal,r,OrthogonalSlice.tangential]
  apply Finset.sum_congr rfl
  intro k _
  rw [partial_germ_eq (w k),partial_germ_eq (w k),show projected g χ z p k=OrthogonalSlice.tangential χ z p k from
    (w k).self_of_nhds]

theorem horizontal_residual {g : Space5 → MetricMatrix} {z : ℝ} {p : CoordinateSpace 4}
    {V χ : Space5 → Space5} (h : RegularAt g (insertSlice z p))
    (r : ∀ i, DifferentiableAt ℝ (fun y => V y i) (insertSlice z p))
    (s : ∀ i, DifferentiableAt ℝ (fun y => χ y i) (insertSlice z p))
    (vertical : ∀ᶠ y in 𝓝 (insertSlice z p), χ y 0=0) (dt : MetricMatrix) (i j : Fin 4) :
    let x := insertSlice z p
    let N := depth g x
    let m := induced g z
    let drift := trace (raised g x)/(2*N^2)-advance g (depth g) x/N^3+V x 0
    residual g dt V χ x i.succ j.succ =
      (dt i.succ j.succ - lieMetric m (OrthogonalSlice.tangential χ z) p i j) -
        (material g (S g) x i j - square g x i j)/N^2
        - drift*S g x i j + 2*fibreRicci m p i j
        - 2*hessian m (fun y => depth g (insertSlice z y)) p i j/N
        - lieMetric m (projected g V z) p i j := by
  dsimp only
  rw [OrthogonalSlice.residual,ricci_five h,lie_horizontal (V:=χ) h s,lie_horizontal (V:=V) h r,
    projected_vertical vertical,vertical.self_of_nhds]
  ring

end Ricci5.LocalMetric.ShiftedSlice
