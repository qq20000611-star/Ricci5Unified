import Ricci5.KummerBalanceForm

/-! # Congruence of spacetime metric matrices over the heat jet ring -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual Kummer.AxisHeat
open HeatJet (Row Square form)
open Bochner hiding christ
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g f : Jet V} {b d : Sharp V} {dt : Form V} {A : Square}
  {a : Frame V Ix} {B : Ix → Ix → HeatJet.Jet A} {p q : Row} {i j k : Ix} {w : V} {D : V → V}

namespace Data
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (a : Frame V Ix) (A : Square) (b : Sharp V) (u : Data V (Lin V W))
  (v : Data V V) (l : Dual W)

open Matrix

def map (L : LinearJet V) (R : Lin V V) (i j : Ix) := (line L R (a.e i)).take a A b (a.l j)

theorem action (L : LinearJet V) (R : Lin V V) (g : Jet V) (dt : Form V)
    (h : A = co a b) :
    of (chart a A (L.act g) (time L R g dt) b) =
      of (map a A b L R) * of (chart a A g dt b) * (of (map a A b L R))ᵀ := by
  ext i j : 1
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  change cov _ _ _ _ _ _ _ = _
  rw [←act,take_form _ _ _ _ _ _ _ h,form]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold map
  ring

omit [FiniteDimensional ℝ V] in
theorem push_mul {R : Type*} [CommRing R] (M H : Ix → Ix → R) :
    of (HeatJet.push M H) = (of H)ᵀ * of M * of H := by
  ext i j : 1
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,Finset.sum_mul,
    HeatJet.push,form]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

omit [FiniteDimensional ℝ V] in
theorem cancel {R : Type*} [CommRing R] (M H : Ix → Ix → R) (N K : Matrix Ix Ix R)
    (m : of M * N = 1) (h : of H * K = 1) :
    of (HeatJet.push M H) * (K * N * Kᵀ) = 1 := by
  have t := mul_eq_one_comm.mp h
  rw [push_mul,←mul_assoc,←mul_assoc,mul_assoc _ (of H),h,mul_one,
    mul_assoc _ (of M),m,mul_one,←transpose_mul,t,transpose_one]

end Data

end Ricci5.Balance
