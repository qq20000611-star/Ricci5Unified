import Ricci5.KummerCylinderEnvelope

/-! # Bounds for the constant linear reparametrization of a cylinder -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {J : Type*} {q : I → Coeff J} {u : J → I → Field}

variable {p : Ultrafilter I} {Q : Coeff J} {L : J → Field}

variable (P : BasisChange)

def stretch : ℝ := max 1 ‖P.toContinuousLinearMap‖

theorem one_stretch : 1 ≤ stretch P := le_max_left _ _
theorem positive : 0 < stretch P := zero_lt_one.trans_le (one_stretch P)

theorem linear_norm (x : E) : ‖P x‖ ≤ stretch P * ‖x‖ :=
  (P.toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem linear_near (b : Near z y r) : Near (change P z) (change P y) (stretch P * r) := by
  apply change_near (one_stretch P) _ b
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact linear_norm _ _

theorem linear_entry (i j : Ix) : |P (e i) j| ≤ stretch P :=
  (coord_le _ _).trans ((linear_norm P _).trans_eq (by rw [norm_e,mul_one]))

theorem linear_sum (i : Ix) {u : Ix → ℝ} (h : ∀ j, |u j| ≤ M) :
    |∑ j, u j * P (e i) j| ≤ 5 * (M * stretch P) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [Ix] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    (abs_mul _ _).trans_le (mul_le_mul (h j) (linear_entry P i j) (abs_nonneg _) ((abs_nonneg _).trans (h j))))

theorem linear_two (i j : Ix) {u : Ix → Ix → ℝ} (h : ∀ k l, |u k l| ≤ M) :
    |∑ k, ∑ l, u k l * P (e i) k * P (e j) l| ≤
      25 * stretch P ^ 2 * M := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have v (k : Ix) := linear_sum P j (u:=fun l => u k l * P (e i) k)
    (M:=M * stretch P) (fun l => (abs_mul _ _).trans_le (mul_le_mul (h k l)
      (linear_entry P i k) (abs_nonneg _) ((abs_nonneg _).trans (h k l))))
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun k _ => v k)).trans
  simp [Ix]; exact le_of_eq (by ring)

theorem word_two (h : degree w = 2) :
    w = [none] ∨ ∃ i j, w = [some i,some j] := by
  cases w with
  | nil => simp at h
  | cons i w =>
    cases i with
    | none =>
      simp [cost] at h
      exact .inl (by rw [word_zero h])
    | some i =>
      simp [cost] at h
      rcases word_one (w:=w) (by omega) with rfl|⟨j,rfl⟩
      · simp at h
      exact .inr ⟨i,j,rfl⟩

end Ricci5.Cylinder
