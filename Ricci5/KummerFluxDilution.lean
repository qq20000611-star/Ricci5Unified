import Ricci5.KummerFluxReserve

/-! # The square of the allowed amplitude is negligible compared with length cubed -/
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

def constant (L : Setup) :=
  max ((Safety.total L lower)^5 / Reading.shrink L ^ 3) (Safety.constant L lower ^ 5)

theorem length_pos (q : RingAt a) : 0 < Parcel.length q := by
  cases q with
  | inl y => exact Reading.span_pos L y.valid.regular
  | inr y => exact y.positive

theorem volume (m : L.p.m = 1000) (q : RingAt a) (v : a.l ≤ 1) :
    (amp order q)^2 / (Parcel.length q)^3 ≤ constant L * a.l^((1:ℝ)/2) := by
  have h := lower_valid m
  have u := a.small
  cases q with
  | inl y =>
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have j := Safety.outer h (by norm_num [lower,order]) v y
    rw [Reading.weight,← mul_div_assoc,div_le_iff₀ y.valid.regular] at j
    change (Safety.budget a.l / ((Reading.reach L y.t y.x)^(order+1)/ρ y.x)⁻¹)^2 /
      (Reading.shrink L * ρ y.x)^3 ≤ _
    rw [inv_div]
    exact reserve u y.valid.regular (Reading.shrink_pos _) 
      (Reading.reach_pos _ _ y.valid.regular) j
  | inr y =>
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have j := reserve u y.positive one_pos y.clock_pos (Safety.mass h y.focus)
    rw [one_mul,one_pow,div_one] at j
    exact j

theorem vanishes (m : L.p.m = 1000) (w : Run L order p) (A : ∀ i, RingAt (w.index i)) :
    Tendsto (fun i => (w.amplitude A i)^2 / (Parcel.length (A i))^3) p (𝓝 0) := by
  have k := w.small.mono_right (nhdsWithin_le_nhds)
  have d := (k.rpow_const (p:=(1:ℝ)/2) (Or.inr (by norm_num))).const_mul (constant L)
  rw [Real.zero_rpow (by norm_num),mul_zero] at d
  refine squeeze_zero' ?_ ?_ d
  · filter_upwards with i
    exact div_nonneg (sq_nonneg _) (pow_nonneg (length_pos _).le _)
  · filter_upwards [k.eventually (gt_mem_nhds zero_lt_one)] with i v
    exact volume m _ (le_of_lt v)

end Ricci5.Flux

