import Ricci5.KummerSpokeSource

/-! # Two-point estimates including separated axial scales -/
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

theorem remote (m : Paid F M) (d : Degree u N) (j : Fin 3) (e : 0 < h)
    (l : F.extent ≤ 2*h) :
    |F.entry u j| ≤ 64*M*h^L.p.α := by
  have n := paid_nn m
  have v : F.extent ≤ 2*h^L.p.α := by
    rcases le_total h 1 with t|t
    · have f := Real.rpow_le_rpow_of_exponent_ge e t L.p.holder.lt.le
      rw [Real.rpow_one] at f
      linarith
    linarith [Real.one_le_rpow t L.p.holder.pos.le,unit F]
  refine (single m d j).trans ?_
  linarith only [mul_le_mul_of_nonneg_left v n]

theorem past (m : Paid F M) (n : Paid G M) (d : Degree u N) (j : Fin 3)
    (i : G.pin.1 ≤ F.pin.1) (e : 0 < h) (r : distP F.pin G.pin ≤ h) :
    |G.entry u j - F.entry u j| ≤ 128*M*h^L.p.α := by
  have k := (close_dist _ _).inc r
  rcases le_total h F.extent with v|v
  · exact (near m d j i (k.inc v) e r).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (paid_nn m)) (Real.rpow_nonneg e.le _))
  have w := F.stretch G k
  exact (abs_sub _ _).trans ((add_le_add (remote n d j e (by linarith))
    (remote m d j e (by linarith))).trans_eq (by ring))

theorem both (m : Paid F M) (n : Paid G M) (d : Degree u N) (j : Fin 3)
    (e : 0 < h) (r : distP F.pin G.pin ≤ h) :
    |G.entry u j - F.entry u j| ≤ 128*M*h^L.p.α := by
  rcases le_total G.pin.1 F.pin.1 with i|i
  · exact past m n d j i e r
  rw [abs_sub_comm]
  exact past n m d j i e ((distP_comm _ _).trans_le r)

end Ricci5.Spoke
