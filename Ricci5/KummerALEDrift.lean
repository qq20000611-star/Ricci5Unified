import Ricci5.KummerALETransport

/-! # The full material derivative of the Euler coframe -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice
local notation "∂" => LocalMetric.partialDeriv
variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

theorem material_E (h : 0 < b) (p : x ∈ chart 0) (u : Spin) (d : ℝ) (i j : Fin 4) :
    sign i * (amp b (x 0) * d/2) * E b x i j -
      rowLie (beta b u) (fun y => E b y i) x j =
    (drift b (amp b (x 0)) d u * E b x) i j := by
  rw [lie_E h]
  have nz := rad_pos h (x 0)
  cases i using Fin.cases with
  | zero =>
    change _ - _ * rowLie (beta b u) (fun _ => dx 0) x j = _
    rw [radial_zero]
    simp [sign,drift,Matrix.mul_apply,Fin.sum_univ_four]
    ring
  | succ i =>
    change _ - _ * rowLie (beta b u) (fun y => link y i) x j = _
    rw [link_rate h p, rates_partial h]
    have a := rad_four b (x 0)
    fin_cases i <;> simp [sign,drift,Matrix.mul_apply,Fin.sum_univ_four,E_entry,
      show forms x 0 = dx 0 from rfl,show forms x 1 = link x 0 from rfl,
      show forms x 2 = link x 1 from rfl,show forms x 3 = link x 2 from rfl,
      weight,next,rates,radialRates,turn,amp,slope] <;>
      field_simp <;> first | ring1 | (rw [a]; ring)

theorem E_material_rate {B : ℝ → ℝ} (k : HasDerivAt B d t) (h : 0 < B t)
    (p : x ∈ chart 0) (u : Spin) (i j : Fin 4) :
    HasDerivAt (fun y => E (B y) x i j)
      ((drift (B t) (amp (B t) (x 0)) d u * E (B t) x) i j +
        rowLie (beta (B t) u) (fun y => E (B t) y i) x j) t := by
  rw [←material_E h p,sub_add_cancel]
  exact E_rate k h x i j

end Ricci5.ALE
