import Ricci5.KummerVariableInterior
import Ricci5.FibreCovector

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact second-order system for the cotangent rough Laplacian.
The connection corrections involve no second derivatives of v. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder
open LocalMetric
namespace SecondOrder
local notation "D" => partialDeriv
open LocalMetric.ShiftedSlice Matrix
local notation "Γ" => christoffel
abbrev MetricField := E → CoordinateMatrix 4
def entries (u : E → E) (j : I) (x : E) := u x j

variable {m : MetricField} {v : E → E} {x : E}

def remainder (m : MetricField) (v : E → E) (i k j : I) (x : E) :=
  ((∑ l, D (fun z => Γ m z l k j) i x * v x l) +
   ∑ l, Γ m x l k j * D (entries v l) i x) +
  (∑ l, Γ m x l i k * gradOne m v x l j) +
   ∑ l, Γ m x l i j * gradOne m v x k l

def lower (m : MetricField) (r : ℝ) (v : E → E) (j : I) (x : E) :=
  ∑ i, ∑ k, (r*(m x)⁻¹ i k) * remainder m v i k j x

def leading (m : MetricField) (r : ℝ) (v : E → E) (j : I) (x : E) :=
  ∑ i, ∑ k, (r*(m x)⁻¹ i k) * D (D (entries v j) k) i x

def variation (m : MetricField) (r : ℝ) : Coefficients :=
  fun l k i x => if l=0 then r*(m x)⁻¹ i k - (if i=k then 1 else 0) else 0

theorem leading_eq (hm : RegularAt m x) (hv : ∀ j, ContDiffAt ℝ 2 (entries v j) x)
    (r : ℝ) (j : I) :
    leading m r v j x = r * roughOne m v x j + lower m r v j x := by
  have H (i k : I) : D (D (entries v j) k) i x =
      nablaTensor m (gradOne m v) x i k j + remainder m v i k j x := by
    rw [nablaTensor,grad_deriv (b:=v) hm hv,remainder]
    unfold entries
    ring
  unfold roughOne leading lower
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [H]; ring

theorem exact_rows (hv : ∀ j, ContDiffAt ℝ 2 (entries v j) x) (j l : I) :
    coordinateRows (chartGrad (entries v) j) l x =
      if l=0 then ∑ i, D (D (entries v j) i) i x else 0 := by
  have comm := partials_commute (hv j)
  fin_cases l <;> simp [coordinateRows,chartGrad,FlatCone.rows,Fin.sum_univ_four]
  · rw [comm 0 1,comm 2 3]; ring
  · rw [comm 0 2,comm 3 1]; ring
  · rw [comm 0 3,comm 1 2]; ring

theorem variable_rows (hm : RegularAt m x) (hv : ∀ j, ContDiffAt ℝ 2 (entries v j) x)
    (r : ℝ) (j l : I) :
    chartVariableRows (variation m r) (chartGrad (entries v) j) l x =
      if l=0 then r * roughOne m v x j + lower m r v j x else 0 := by
  rw [chartVariableRows,exact_rows hv,← leading_eq hm hv,chartError]
  by_cases hl : l=0
  · rw [if_pos hl,if_pos hl,Finset.sum_comm (f:=fun k i =>
        variation m r l k i x * chartGrad (chartGrad (entries v) j) k i x)]
    simp [variation,hl,chartGrad,sub_mul,Finset.sum_sub_distrib,ite_mul,leading]
  · simp [variation,hl]

end SecondOrder
end Ricci5.Kummer.Schauder
