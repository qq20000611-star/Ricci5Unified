import Ricci5.KummerSpokeReach

/-! # Pointwise bounds and one-sided oscillation for all period slots -/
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

def Degree (u : Slot) (N : ℕ) := (u = .v ∧ N = 0) ∨ HasOrder u N

omit [FlatShape] in
theorem Degree.le (d : Degree u N) : N ≤ 2 := by
  rcases d with ⟨_,rfl⟩ | h
  · decide
  exact h.degree.2

def Paid (f : Focus a) (M : ℝ) := f.mass^2 ≤ M * f.extent^3

theorem paid_nn (h : Paid F M) : 0 ≤ M :=
  (nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h) (pow_pos F.long 3))

theorem source (d : Degree u N) (F : Focus a) (j : Fin 3) :
    Terminal.Source (cyl L.slab F.pin (2*F.extent)) (L.field a.l a.H j u) L.p.α
      (0-(N:ℝ)) F.extent (32*F.mass^2) := by
  rcases d with ⟨rfl,rfl⟩|g
  · simpa only [Nat.cast_zero,sub_zero,←mul_assoc,show (2:ℝ)*16=32 by norm_num] using!
      (F.full j).value (p:=L.slab) F.long (by positivity) (rect_cyl _ _ _)
        (Setup.field_regular a.phase j).1
  exact g.estimate F j

theorem unit (F : Focus a) : F.extent ≤ 1 := by linarith [F.short]

theorem scale (m : Paid F M) (d : Degree u N) :
    32*F.mass^2 * F.extent^(0-(N:ℝ)) ≤ 32*M * F.extent := by
  rw [zero_sub,Real.rpow_neg F.long.le,Real.rpow_natCast,←div_eq_mul_inv,
    div_le_iff₀ (pow_pos F.long _)]
  have b := pow_le_pow_of_le_one F.long.le (unit F) (show N+1 ≤ 3 by have := d.le; omega)
  have l := m.trans (mul_le_mul_of_nonneg_left b (paid_nn m))
  rw [pow_succ F.extent] at l
  linarith only [l]

theorem single (m : Paid F M) (d : Degree u N) (j : Fin 3) :
    |F.entry u j| ≤ 32*M*F.extent :=
  ((source d F j).sup F.pin (cyl_self (Setup.mem F.mem) (by linarith [F.long]))).trans (scale m d)

theorem near (m : Paid F M) (d : Degree u N) (j : Fin 3)
    (i : G.pin.1 ≤ F.pin.1) (k : Close F.pin G.pin F.extent)
    (e : 0 < h) (r : distP F.pin G.pin ≤ h) :
    |G.entry u j - F.entry u j| ≤ 32*M*h^L.p.α := by
  have v := (source d F j).osc
    (cyl_self (Setup.mem F.mem) (by linarith [F.long])) (F.past G i k) e r
  rw [Real.rpow_sub F.long,←mul_div_assoc] at v
  have l := Real.rpow_le_rpow_of_exponent_ge F.long (unit F) L.p.holder.lt.le
  rw [Real.rpow_one] at l
  refine v.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ (Real.rpow_pos_of_pos F.long _)).mpr ?_)
    (Real.rpow_nonneg e.le _))
  exact (scale m d).trans (mul_le_mul_of_nonneg_left l (mul_nonneg (by norm_num) (paid_nn m)))

end Ricci5.Spoke
