import Ricci5.KummerB3WedgeMetric
import Ricci5.KummerB3PeriodRate

/-! # Realizing the reference and moving Hodge stars -/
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


/-- The reference star in the frame convention used by PeriodForm.wedge. -/
def hodge (M : Mat) : Mat :=
  !![0,-M 2 3,M 1 3,-M 1 2;
     M 2 3,0,-M 0 3,M 0 2;
     -M 1 3,M 0 3,0,-M 0 1;
     M 1 2,-M 0 2,M 0 1,0]

theorem hodge_pair (A B : Mat) (b : Bᵀ = -B) : pair (hodge A) B = wedge A B := by
  simp [hodge,wedge,pair,tensorPair,Fin.sum_univ_four,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  rw [skew_entry b 0 1,skew_entry b 0 2,skew_entry b 0 3,skew_entry b 1 2,
    skew_entry b 1 3,skew_entry b 2 3]
  ring

theorem hodge_hodge (A : Mat) (a : Aᵀ = -A) : hodge (hodge A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hodge,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;>
    linarith [skew_entry a 0 0,skew_entry a 1 1,skew_entry a 2 2,skew_entry a 3 3,
      skew_entry a 0 1,skew_entry a 0 2,skew_entry a 0 3,skew_entry a 1 2,skew_entry a 1 3,
      skew_entry a 2 3]

theorem hodge_pos (v : Fin 3 → ℝ) : hodge (rightQuaternion v) = rightQuaternion v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hodge,rightQuaternion,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

theorem hodge_neg (v : Fin 3 → ℝ) : hodge (quaternionMatrix v) = -quaternionMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hodge,quaternionMatrix,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]

def StarOn (F : FormSpace μ H) (L : End H) :=
  ∀ u, F.val (L u) =ᵐ[μ] fun x => hodge (F.val u x)

namespace StarOn
variable {F : FormSpace μ H} {L : End H} (s : StarOn F L)
include s

theorem cup (u v) : ⟪L u,v⟫ = ∫ x, wedge (F.val u x) (F.val v x) ∂μ := by
  rw [F.eval]
  apply integral_congr_ae
  filter_upwards [s u,F.skew v] with x e h
  rw [e,hodge_pair _ _ h]

theorem symmetric (u v) : ⟪L u,v⟫ = ⟪u,L v⟫ := by
  rw [s.cup,real_inner_comm (L v),s.cup]
  apply integral_congr_ae
  filter_upwards with x
  unfold wedge
  ring

theorem square (u) : L (L u) = u := by
  apply F.ext_ae
  filter_upwards [s u,s (L u),F.skew u] with x e a b
  rw [a,e,hodge_hodge _ b]

end StarOn

end Ricci5.Kummer.Projection.Tensor

