import Ricci5.KummerDepotRate

/-! # Additional decay of feedback uniformly on each doubled cylinder -/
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

variable (H₀ : ∀ i, Focus (w.index i))

def factor (H : ∀ i, Focus (B i)) (i : ℕ) := multiplier (H i)

theorem rate (e₀ : L.p.m = 1000) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) :
    Feedback.Rate w (shifted H₀) (scale H₀) (base H₀) z (factor H₀) := by
  have t := gain e₀ w.small H₀
  have l := bounds H₀ h d
  constructor
  · have k := t.const_mul 4
    rw [mul_zero] at k
    apply squeeze_zero' _ _ k
    · filter_upwards with i
      exact mul_nonneg (pos_multiplier _).le (div_nonneg (pos _).le (Focus.long _).le)
    filter_upwards [l] with i b
    have a := (H₀ i).long
    rw [mul_left_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (pos_multiplier (H₀ i)).le
    apply (div_le_div_of_nonneg_left (pos _).le (half_pos a) b.2.2.2).trans_eq
    rw [radius]
    field_simp
    ring
  have k := t.const_mul 8
  rw [mul_zero] at k
  apply squeeze_zero' _ _ k
  · filter_upwards with i
    exact mul_nonneg (pos_multiplier _).le (positive _ _ _ _ _ _).le
  filter_upwards [l] with i b
  rw [mul_left_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_left (b.2.1.trans (mul_le_mul_of_nonneg_left
    (le_div_self (H₀ i).positive.le (H₀ i).long (by linarith [(H₀ i).short]))
    (by norm_num))) (pos_multiplier _).le

theorem echo (e₀ : L.p.m = 1000) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) (b₀ : Tip) (j : Fin 3) :
    Decays p 1 L.p.α (fun i y => factor H₀ i * price c H₀ i *
      Echo.signal w (shifted H₀) (scale H₀) (base H₀) b₀ i y j) z := by
  obtain ⟨r,m⟩ := anchor H₀ h d
  exact Feedback.signal_decay m (rate H₀ e₀ h d) b₀ j

end Ricci5.Depot
