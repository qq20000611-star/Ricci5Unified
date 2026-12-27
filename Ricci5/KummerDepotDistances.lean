import Ricci5.KummerDepotCoordinates

/-! # Preservation of parabolic Hölder differences in the doubled cylinder -/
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

theorem near (F : Focus A) (h : distP u₀ u₁ ≤ r) :
    AxisHeat.Near (coordinates F u₀) (coordinates F u₁) (r/radius F) := by
  have d := pos F
  have g := (close_dist u₀ u₁).inc h
  constructor
  · simp only [coordinates,←sub_smul,norm_smul,AxisHeat.e,EuclideanSpace.single,PiLp.norm_single,
      norm_one,mul_one,Real.norm_eq_abs,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos d]
    exact div_le_div_of_nonneg_right g.space d.le
  simp only [coordinates,←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (sq_pos_of_pos d),
    div_pow]
  exact div_le_div_of_nonneg_right g.time (sq_nonneg _)

def scaled (F : Focus A) (K : ℝ) (f : Fn) (z : Y) := K * f (mapPoint F z)

theorem secant (a : Admits A.T (radius F) F.t) {f : Fn}
    (h : AxisHeat.Osc (region true) (scaled F K f) L.p.α 1)
    (m : u₀ ∈ cyl L.slab F.pin F.mass) (n : u₁ ∈ cyl L.slab F.pin F.mass)
    (v : 0 < r) (j : distP u₀ u₁ ≤ r) (k : 0 < K) :
    K * |f u₁ - f u₀| ≤ F.mass^(-L.p.α) * r^L.p.α := by
  have l := h (contains a m) (contains a n) (div_pos v (pos F)) (near F j)
  rw [scaled,scaled,recovers,recovers,←mul_sub,abs_mul,abs_of_pos k,one_mul] at l
  apply l.trans
  rw [Real.rpow_neg F.positive.le,mul_comm,←div_eq_mul_inv,←Real.div_rpow v.le F.positive.le]
  exact Real.rpow_le_rpow (div_nonneg v.le (pos F).le)
    (div_le_div_of_nonneg_left v.le F.positive (by unfold radius; linarith [F.positive]))
    L.p.holder.pos.le

end Ricci5.Depot
