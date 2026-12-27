import Ricci5.KummerB3HodgeStar
import Mathlib.MeasureTheory.Function.L2Space

/-! # The six independent real coordinates in an orthonormal four-frame -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator


namespace TwoForms

abbrev Fibre := EuclideanSpace ℝ (Fin 6)

def unpack (u : Fibre) : Mat :=
  !![0, u 0, u 1, u 2;
    -u 0, 0, u 3, u 4;
    -u 1, -u 3, 0, u 5;
    -u 2, -u 4, -u 5, 0]

def pack (A : Mat) : Fibre :=
  WithLp.toLp 2 ![A 0 1,A 0 2,A 0 3,A 1 2,A 1 3,A 2 3]

theorem skew (u : Fibre) : (unpack u)ᵀ = -unpack u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unpack]

theorem read (A : Mat) (a : Aᵀ = -A) : unpack (pack A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unpack,pack] <;>
    linarith [skew_entry a 0 0,skew_entry a 1 1,skew_entry a 2 2,skew_entry a 3 3,
      skew_entry a 0 1,skew_entry a 0 2,skew_entry a 0 3,
      skew_entry a 1 2,skew_entry a 1 3,skew_entry a 2 3]

theorem duality (u v : Fibre) : pair (unpack u) (unpack v) = ⟪u,v⟫ := by
  simp [unpack,pair,tensorPair,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

def decode : Fibre →ₗ[ℝ] Mat where
  toFun := unpack
  map_add' := by
    intro u v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unpack,add_comm]
  map_smul' := by
    intro c u
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unpack]

def encode : Mat →ₗ[ℝ] Fibre where
  toFun := pack
  map_add' := by
    intro A B
    ext i
    fin_cases i <;> rfl
  map_smul' := by
    intro c A
    ext i
    fin_cases i <;> rfl

end TwoForms
end Ricci5.Kummer.Projection.Tensor

