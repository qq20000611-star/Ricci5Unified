import Ricci5.KummerCompensateHorizontal

/-! # Symmetric contraction of first derivatives in a diffusion product rule -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatJet

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Compensate
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

abbrev Row := Ix → ℝ
abbrev Square := Ix → Row

def pairing (a : Square) (u v : Row) :=
  ∑ i, (∑ j, (a i j + a j i) * u j) * v i

theorem pairing_comm (a : Square) (u v : Row) :
    pairing a u v = pairing a v u := by
  simp only [pairing,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pairing_add (a : Square) (u v w : Row) :
    pairing a u (v+w) = pairing a u v + pairing a u w := by
  simp only [pairing,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem pairing_smul (a : Square) (u v : Row) (c : ℝ) :
    pairing a u (c • v) = c * pairing a u v := by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pairing_left (a : Square) (u v w : Row) (b c : ℝ) :
    pairing a (b • u + c • v) w = b * pairing a u w + c * pairing a v w := by
  rw [pairing_comm,pairing_add,pairing_smul,pairing_smul,pairing_comm a w,pairing_comm a w]

theorem pairing_symm {a : Square} (h : ∀ i j, a i j = a j i) (u v : Row) :
    pairing a u v = 2 * ∑ i, ∑ j, a i j * u i * v j := by
  rw [pairing_comm]
  simp only [pairing,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h j i]; ring

end Ricci5.HeatJet
