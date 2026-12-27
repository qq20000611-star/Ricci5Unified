import Ricci5.KummerB3TwoSpace

/-! # A signed orthonormal basis for constant two-forms -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator
open Graph
namespace TwoForms.Example

abbrev Idx := Fin 3
def c : ℝ := Real.sqrt 2 / 2
theorem square_c : c*c = 1/2 := by
  unfold c
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def pos : Idx → Fibre := ![
  WithLp.toLp 2 ![c,0,0,0,0,-c],
  WithLp.toLp 2 ![0,c,0,0,c,0],
  WithLp.toLp 2 ![0,0,c,-c,0,0]]

def neg : Idx → Fibre := ![
  WithLp.toLp 2 ![c,0,0,0,0,c],
  WithLp.toLp 2 ![0,c,0,0,-c,0],
  WithLp.toLp 2 ![0,0,c,c,0,0]]

theorem plus (i : Idx) : hodge (unpack (pos i)) = unpack (pos i) := by
  fin_cases i <;> simp [hodge,unpack,pos]

theorem minus (i : Idx) : hodge (unpack (neg i)) = -unpack (neg i) := by
  fin_cases i <;> simp [hodge,unpack,neg]

theorem orthogonal (i j : Idx) :
    ⟪pos i,pos j⟫ = (if i=j then 1 else 0) ∧
    ⟪neg i,neg j⟫ = (if i=j then 1 else 0) ∧ ⟪pos i,neg j⟫ = 0 := by
  simp only [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [pos,neg,Fin.sum_univ_succ,square_c] <;> nlinarith [square_c]

theorem spans (v : Fibre) : ∃ a b : Idx → ℝ,
    v = (∑ i, a i • pos i) + ∑ i, b i • neg i := by
  refine ⟨![c*(v 0-v 5),c*(v 1+v 4),c*(v 2-v 3)],
    ![c*(v 0+v 5),c*(v 1-v 4),c*(v 2+v 3)],?_⟩
  ext i
  fin_cases i <;> simp [pos,neg,Fin.sum_univ_three] <;>
    linear_combination -(2 * (v _)) * square_c

end TwoForms.Example
end Ricci5.Kummer.Projection.Tensor

