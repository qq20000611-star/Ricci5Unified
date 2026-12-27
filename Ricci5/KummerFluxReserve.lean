import Ricci5.KummerNonlinearExistence

/-! # A positive power left over for squared Ricci at the physical radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order)
open Parcel (Run amp)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}

def lower : ℝ := (order+1)*2/5 - 1

variable {d N u : ℝ}
omit [FlatShape] in
theorem reserve (hl : 0 < l) (hr : 0 < r) (hd : 0 < d) (hu : 0 < u)
    (m : l * u ^ (lower+1) ≤ N * r) :
    (Safety.budget l / (r / u ^ (order+1)))^2 / (d*r)^3 ≤
      N^5 / d^3 * l^((1:ℝ)/2) := by
  have v := pow_le_pow_left₀ (by positivity) m 5
  have k : (u^(lower+1))^5 = (u^(order+1))^2 := by
    rw [← Real.rpow_mul_natCast hu.le,← Real.rpow_mul_natCast hu.le]
    congr 1
    unfold lower
    push_cast
    ring
  rw [mul_pow,mul_pow,k] at v
  have q : Safety.budget l ^ 2 = l ^ ((1:ℝ)/2) * l^5 := by
    rw [Safety.budget,← Real.rpow_mul_natCast hl.le,← Real.rpow_natCast l 5,
      ← Real.rpow_add hl]
    norm_num
  rw [div_div_eq_mul_div,div_pow,mul_pow,q]
  field_simp
  convert v using 1
  ring

omit [FlatShape] in
theorem lower_valid (h : L.p.m = 1000) :
    (L.p.m : ℝ) + 1/2 ≤ lower+1 := by
  rw [h]
  norm_num [lower,order]

end Ricci5.Flux
