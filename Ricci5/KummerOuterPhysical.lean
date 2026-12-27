import Ricci5.KummerOuterCell
import Ricci5.KummerA2Product
import Ricci5.KummerFlatShape

/-! # Physical axis and period basis for the half-lattice symmetric Kummer cover -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Outer

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
open Metric
variable {z y : Y} {x : E} {b c d C D M T : ℝ} {F G H : Field} {i : Dir} {w : Word}

variable {v : N} {n m : ℕ}

variable {U V : Tower}

variable {s t a : ℝ} {A : E ≃L[ℝ] E} {S : Set E} {L : E →L[ℝ] ℝ} {f g : E → ℝ}

open Kummer
open Kummer.AxisHeat.ProductLattice (tail join_zero tail_join)

def xyz : E ≃L[ℝ] ℝ × Hopf.Source := LinearEquiv.toContinuousLinearEquiv {
  toFun x := (x 0,tail x)
  invFun p := ProductLattice.join p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i
    cases i using Fin.cases <;> simp [ProductLattice.join]
  right_inv p := Prod.ext (join_zero p.1 p.2) (tail_join p.1 p.2) }

variable [FlatShape]

def radians : Hopf.Source ≃L[ℝ] Hopf.Source :=
  toBasis.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (4 * Real.pi) (by positivity)))

def angles : E ≃L[ℝ] E :=
  (xyz.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr radians)).trans xyz.symm

theorem radians_value (x : Hopf.Source) : radians x = (4*Real.pi) • toBasis x := rfl

theorem angles_apply (x : E) : angles x = ProductLattice.join (x 0) (radians (tail x)) := rfl

@[simp] theorem angles_axis (t : ℝ) : angles (axisPt t) = axisPt t := by
  have a : tail (axisPt t) = 0 := by ext i; simp [axisPt,e]
  rw [angles_apply,a,map_zero]
  ext i
  cases i using Fin.cases <;> simp [axisPt,e,ProductLattice.join]

@[simp] theorem angles_event (t : ℝ) : event angles t = axisPt t :=
  angles.symm_apply_eq.mpr (angles_axis _).symm

theorem aligned : Aligned angles := by
  intro x
  rw [angles_apply,angles_apply,ProductLattice.tail_reflect,map_neg]
  ext i
  cases i using Fin.cases <;> simp [ProductLattice.join,reflectSign]

def physical := cell aligned

theorem physical_mem (x : E) : x ∈ physical.Λ ↔
    (∃ k : ℤ, x 0 = k * (2*Real.pi)) ∧
      (∀ i : Fin 4, ∃ k : ℤ, 2*toBasis (tail x) i = k) := by
  change x ∈ ((cell aligned).Λ : Set E) ↔ _
  rw [cell_periods]
  change (∀ i, ∃ k : ℤ, angles x i = k * (2 * Real.pi)) ↔ _
  rw [Fin.forall_fin_succ]
  have d (i : Fin 4) (k : ℤ) :
      angles x i.succ = k * (2 * Real.pi) ↔ 2*toBasis (tail x) i = k := by
    rw [← ProductLattice.tail_apply,angles_apply,ProductLattice.tail_join,radians_value,
      Pi.smul_apply,smul_eq_mul,show 4*Real.pi*toBasis (tail x) i =
        2*toBasis (tail x) i * (2*Real.pi) by ring]
    exact mul_left_inj' (by positivity)
  simp_rw [d]
  simp only [angles_apply,ProductLattice.join_zero]

end Ricci5.Outer
