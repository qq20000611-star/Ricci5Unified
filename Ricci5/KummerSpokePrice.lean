import Ricci5.KummerSpokeDivide

/-! # Factoring the exact exterior weights into bounded ratios and vanishing powers -/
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

def ratio (Q : Probe a) := size Q^2 / Q.radius
def exposure (Q : Probe a) := envelope Q / Q.radius^4

theorem expense (Q : Probe a) :
    exposure Q = constant L * a.l^2 * size Q^1986 * ratio Q^4 := by
  rw [exposure,envelope,ratio,div_pow,←pow_mul,←mul_div_assoc,
    mul_assoc (constant L * _),←pow_add]

theorem restore (Q : Probe a) : small Q = exposure Q * Q.radius^2 := by
  have := Q.positive
  unfold small exposure
  field_simp

omit [FlatShape] in
theorem power (d : 0 < l) : (l^2)^2 / Safety.budget l = l^((5:ℝ)/4) := by
  unfold Safety.budget
  rw [show (5:ℝ)/4 = 4-11/4 by norm_num,Real.rpow_sub d,Real.rpow_ofNat]
  ring

theorem price (Q : Probe a) (c : ℝ) :
    (Parcel.amp c (.inl Q))⁻¹ * small Q^2 =
      constant L^2 * a.l^((5:ℝ)/4) * size Q^((3980:ℝ)-(c+1)) * ratio Q^4 * ρ Q.x := by
  change (Safety.budget a.l / ((size Q)^(c+1)/ρ Q.x)⁻¹)⁻¹ * _ = _
  rw [div_inv_eq_mul,←power a.small,Real.rpow_sub (pos Q),Real.rpow_ofNat]
  rw [small,div_pow,envelope,mul_pow,mul_pow,←pow_mul,ratio,div_pow,←pow_mul]
  rw [show 1994*2 = 3980+2*4 by norm_num,pow_add]
  have := Q.valid.regular
  rw [mul_inv,inv_div]
  generalize size Q ^ 3980 = D
  ring

end Ricci5.Spoke
