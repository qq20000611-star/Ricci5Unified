import Ricci5.KummerB2RicciSymmetry

/-! # Returning from the orthogonal splitting to fixed product coordinates -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Axis
open OrthogonalSlice (lieMetric)
variable {m : ℕ} {M : MetricFamily 4 m} {V : GaugeFamily 4 m}
    {P : Param 2 → Param m} {u : Param 2} {q : X}

theorem solve_row {g E : MetricMatrix} {b : X} (e : sliceShift g = b) (j) :
    E 0 j = against g E j + ∑ i : IX, E i.succ j * b i := by
  rw [against,Fin.sum_univ_succ]
  simp only [normal_zero,normal_succ,e,mul_one,mul_neg,Finset.sum_neg_distrib]
  ring

theorem prod_shift (r : FamilyRegular M V P u q) :
    sliceShift (product M V P u q) = pathLift V P u 0 q :=
  r.marked.point.shift

theorem row_mixed (r : FamilyRegular M V P u q) {s : ℝ} (p : 0 < s) (j : IX) :
    E M V P u q 0 j.succ / s =
      NH M V P u q j / s + ∑ i, HH M V P u q i j / s ^ 2 * (s * pathLift V P u 0 q i) := by
  rw [solve_row (prod_shift r) (E:=E M V P u q) j.succ,add_div,Finset.sum_div]
  refine congrArg (NH M V P u q j / s + ·) ?_
  exact Finset.sum_congr rfl fun i _ => by unfold HH; field_simp

theorem row_zero (r : FamilyRegular M V P u q) {s : ℝ} (p : 0 < s) :
    E M V P u q 0 0 =
      NN M V P u q + ∑ i : IX,
        (NH M V P u q i / s + E M V P u q 0 i.succ / s) * (s * pathLift V P u 0 q i) := by
  let g := product M V P u q
  let f := E M V P u q
  have e : NN M V P u q = against g f 0 - ∑ i : IX, NH M V P u q i * pathLift V P u 0 q i := by
    rw [NN,Fin.sum_univ_succ]
    simp only [normal_zero,normal_succ,prod_shift r,mul_one,mul_neg,Finset.sum_neg_distrib]
    exact (sub_eq_add_neg ..).symm
  have t (i : IX) :
      (NH M V P u q i / s + E M V P u q 0 i.succ / s) * (s * pathLift V P u 0 q i) =
      NH M V P u q i * pathLift V P u 0 q i + E M V P u q i.succ 0 * pathLift V P u 0 q i := by
    rw [E_symm r _ 0]
    field_simp
  rw [solve_row (prod_shift r) (E:=E M V P u q) 0,e]
  simp only [t,Finset.sum_add_distrib]
  unfold g f
  ring

end Axis
end Ricci5.Kummer.AxialGauge
