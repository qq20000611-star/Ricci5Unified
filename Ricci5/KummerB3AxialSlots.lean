import Ricci5.KummerB3SpatialRate

/-! # The first two relative connection jets of the background -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.Kummer.Projection.Tensor.Coordinate
open Ricci5.LocalMetric
local notation "∂ₓ" => partialDeriv
variable {g f : MetricField} {x : Space5}
open Ricci5.LocalMetric.OrthogonalSlice (Block strain fibreRicci)
variable {ℓ : ℝ} {m : Slice} {z : ℝ} {p : CoordinateSpace 4}

theorem axial_connection (c : ℝ) (b S : Mat) (s : Sᵀ = S) :
    gamma (block c b) (axial S) =
    Slice.coefficients (fun i k => (b*S) k i / 2) (fun i j => -(c*S i j)/2) := by
  have e (i j) : S i j = S j i := congrFun (congrFun s j) i
  funext i j k
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp [gamma,koszul,axial,Slice.coefficients,split_sum,Matrix.mul_apply,e]

theorem block_mul (c e : ℝ) (b v : Mat) :
    block c b * block e v = block (c*e) (b*v) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply,split_sum]

theorem inv_axial (m : Slice) (a : D) :
    inverseD m.dual (axial m.S) a = block 0 (m.db a) := by
  cases a using Fin.cases
  · rw [inverseD,Slice.dual,axial,Fin.cases_zero,block_mul,block_mul]
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Slice.db]
  · ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [inverseD,axial,Slice.db]

theorem axial_change (m : Slice) (h : ∀ a, (m.dS a)ᵀ = m.dS a) :
    changeD m.dual (axial m.S) (fun a => axial (m.dS a)) = m.dC := by
  funext a i j k
  rw [changeD,inv_axial,axial_connection _ _ _ m.symS,Slice.dual,axial_connection _ _ _ (h a)]
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp [Slice.dC,Slice.dRaised,Slice.dLower,Slice.coefficients,add_div]

end Ricci5.Kummer.Projection.Tensor.Coordinate
