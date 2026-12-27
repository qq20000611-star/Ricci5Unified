import Ricci5.KummerDepotTransfer
import Ricci5.KummerSafetyBudget

/-! # Booking the stronger allowance against the first term of the cap bound -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Depot

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos)
variable {A : Stage L} {F G : Focus A}
    {B : ℕ → Stage L} {H : ∀ i, Focus (B i)} {s : ℝ}

variable {u₀ u₁ : Point} {M K : ℝ}
open Weighted (region)

def exponent (c : ℝ) := (c+300+1)/3-1
def constant (L : Setup) (c : ℝ) := (Safety.constant L (exponent c))^3

omit [FlatShape] in
theorem nn (L : Setup) (c : ℝ) : 0 ≤ constant L c :=
  pow_nonneg (Safety.nn _ _) _

omit [FlatShape] in
theorem comparison (h : 0 < s) (u : s ≤ 1) :
    s^((1:ℝ)/3) * Safety.budget s ≤ s^((1:ℝ)/200) * s^3 := by
  unfold Safety.budget
  rw [←Real.rpow_add h,←Real.rpow_natCast s 3,←Real.rpow_add h]
  exact Real.rpow_le_rpow_of_exponent_ge h u (by norm_num)

theorem triple (p₀ : L.p.m = 1000) (u : 2701 ≤ c) (F : Focus A) :
    A.l^3 * F.size^(c+300+1) ≤ constant L c * F.mass^3 := by
  have h := Safety.mass (c:=exponent c) (L:=L)
    (by rw [p₀]; unfold exponent; norm_num; linarith) F
  have x := A.small
  have v := F.pos
  have k := pow_le_pow_left₀ (by positivity) h 3
  rw [mul_pow,mul_pow,←Real.rpow_mul_natCast v.le,
    show (exponent c+1)*((3:ℕ):ℝ) = c+300+1 by unfold exponent; norm_num] at k
  exact k

theorem reserve (p₀ : L.p.m = 1000) (u : 2701 ≤ c) (F : Focus A) (h : A.l ≤ 1) :
    (weight (c+300) F / (A.l^((1:ℝ)/3) * Safety.budget A.l))⁻¹ ≤
      constant L c * L.localSize A.l F.pin F.mass := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (minimum F) (nn L c))
  rw [inv_div,weight,div_div_eq_mul_div,div_le_iff₀ F.positive]
  have d := A.small
  have v := F.pos
  apply (mul_le_mul_of_nonneg_right (comparison d h)
    (Real.rpow_nonneg v.le (c+300+1))).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (triple p₀ u F) (by positivity :
    0 ≤ A.l^((1:ℝ)/200))).trans_eq (by ring)

end Ricci5.Depot
