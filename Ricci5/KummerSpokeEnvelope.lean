import Ricci5.KummerSpokeVariation

/-! # A smooth-size upper bound absorbing three slow derivatives -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spoke

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}
open Dial.Annulus (time place plane)
open BaseMetric (lateral)
open Reading (reach)
variable {F G : Focus a} {P : ∀ i, Probe (B i)} {Q : Probe a}
   {y : Y} {K h : ℝ} {q : C2} {X : ℕ → C2}

def constant (L : Setup) := (2*L.U)^2/L.r^3
def envelope (Q : Probe a) := constant L * a.l^2 * size Q^1994
def small (Q : Probe a) := envelope Q / Q.radius^2

omit [FlatShape] in
theorem positive (L : Setup) : 0 < constant L :=
  div_pos (sq_pos_of_pos (mul_pos (by norm_num) L.U_pos)) (pow_pos L.ap.pos _)

theorem envelope_pos (Q : Probe a) : 0 < envelope Q :=
  mul_pos (mul_pos (positive L) (sq_pos_of_pos a.small)) (pow_pos (pos Q) _)

theorem tiny (Q : Probe a) : 0 < small Q :=
  div_pos (envelope_pos Q) (sq_pos_of_pos Q.positive)

theorem balance (Q : Probe a) : Q.radius^2 * small Q = envelope Q :=
  mul_div_cancel₀ _ (sq_pos_of_pos Q.positive).ne'

theorem paid (e : L.p.m = 1000) (Q : Probe a) (m : z ∈ Convey.Zone) :
    Paid (atPoint Q m) (envelope Q) := by
  let f := atPoint Q m
  have l := Dial.upper f
  rw [e] at l
  have u := pow_le_pow_left₀ f.positive.le l 2
  rw [mul_pow,mul_pow,←pow_mul,show 1000*2 = 1994+2*3 by norm_num,pow_add,pow_mul] at u
  refine u.trans ?_
  change _ ≤ envelope Q * f.extent^3
  rw [f.length,mul_pow L.r]
  have h : 0 < L.r := L.ap.pos
  have d := pow_le_pow_left₀ f.pos.le (room Q m) 1994
  change f.size^1994 ≤ size Q^1994 at d
  calc
    _ ≤ (2*L.U)^2 * a.l^2 * (size Q^1994 * (f.size^2)^3) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right d (pow_nonneg (sq_nonneg _) _))
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      unfold envelope constant
      generalize size Q^1994 = A
      field_simp

end Ricci5.Spoke
