import Ricci5.KummerDepotDistances

/-! # Transferring normalized estimates to the exact cap source norm -/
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

theorem source (a : Admits A.T (radius F) F.t) {f : Fn}
    (h : AxisHeat.Bdd (region true) (scaled F K f) 1)
    (q : AxisHeat.Osc (region true) (scaled F K f) L.p.α 1)
    (k : 0 < K) :
    Terminal.Source (cyl L.slab F.pin F.mass) f L.p.α 0 F.mass K⁻¹ := by
  constructor
  · intro x m
    have b := h _ (contains a m)
    rw [scaled,recovers,abs_mul,abs_of_pos k] at b
    rw [Real.rpow_zero,mul_one,←one_div,le_div_iff₀ k,mul_comm]
    exact b
  intro x m y n r v d
  rw [zero_sub,mul_assoc,←div_eq_inv_mul,le_div_iff₀ k,mul_comm]
  exact secant a q m n v d k

theorem minimum (F : Focus A) :
    A.l^((1:ℝ)/200) * F.mass^2 ≤ L.localSize A.l F.pin F.mass := by
  have d := A.small
  have g := F.positive
  have j : 0 < L.L F.pin := F.long
  unfold Setup.localSize
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg _))

end Ricci5.Depot
