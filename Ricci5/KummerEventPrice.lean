import Ricci5.KummerEventTime

/-! # Cancellation of the radial weight at the critical homogeneity -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Event

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Survey
variable {l : ℝ}
def gain (c r : ℝ) := r / r^(c+1)

omit [FlatShape] in
theorem exact_weight (e : 0 ≤ c+1) (a : 0 < r) (b : 0 < s) (h : 0 < M)
    (j : M ≤ d * r) : |gain c r| * (M^(c+1) / (r*s)) * s ≤ d^(c+1) := by
  have l := Real.rpow_pos_of_pos a (c+1)
  have u : 0 < d := pos_of_mul_pos_left (h.trans_le j) a.le
  rw [gain,abs_of_pos (div_pos a l)]
  calc
    _ = M^(c+1)/r^(c+1) := by field_simp
    _ ≤ _ := (div_le_iff₀ l).mpr (by
      rw [←Real.mul_rpow u.le a.le]; exact Real.rpow_le_rpow h.le j e)

theorem vertex (a : 0 < r) (h : duration L+r^2*z.1 ∈ Ico 0 (duration L)) :
    reach L (duration L+r^2*z.1) (axisPt L.z+r • z.2) ≤ (4*gauge z) * r := by
  have v := Reading.vertex h (axisPt L.z+r • z.2)
  have m : z.1 < 0 := neg_of_mul_neg_right (by linarith [h.2] : r^2*z.1 < 0) (sq_nonneg _)
  have k : duration L - (duration L + r^2*z.1) = r^2*|z.1| := by
    rw [abs_of_neg m]; ring
  rw [k,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq a.le,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos a] at v
  have u : Real.sqrt |z.1| ≤ gauge z := le_max_left _ _
  have l : ‖z.2‖ ≤ gauge z := le_max_right _ _
  linarith [mul_le_mul_of_nonneg_left u a.le,mul_le_mul_of_nonneg_left l a.le]

end Ricci5.Event
