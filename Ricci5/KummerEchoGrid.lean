import Ricci5.KummerTrackingTranslation

/-! # Centering the phase at a time inside the actual slab -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Echo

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

def anchor (w : GroupData (L:=L) e p n) (σ δ θ : ℕ → ℝ) (z : Y) (i : ℕ) : Focus (w.index i) :=
  ⟨if atTime (σ i) (δ i) z ∈ Icc 0 (w.index i).T then atTime (σ i) (δ i) z else 0,
    angle (θ i) (δ i) z,by
      split
      · assumption
      exact ⟨le_rfl,(w.index i).cut.pos.le⟩⟩

include m
theorem actual : ∀ᶠ i in p, (anchor w σ δ θ z i).t = atTime (σ i) (δ i) z := by
  filter_upwards [m.timed.center] with i h
  exact ite_eq_left h

theorem size : ∀ᶠ i in p, (anchor w σ δ θ z i).mass = mass w σ δ θ z i := by
  filter_upwards [actual m] with i h
  rw [Focus.mass,Focus.spin,h]
  rfl

theorem grid : Grid p (anchor w σ δ θ z) σ δ T (z.1,0) := by
  refine ⟨m.timed.pos,?_,⟨|z.1|,?_⟩,(Rescaling.reset m.timed).maps⟩
  · have s := m.scale.mul (Grid.inner (anchor w σ δ θ z) w.small)
    rw [mul_zero] at s
    apply s.congr'
    filter_upwards [size m] with i h
    rw [←h,div_mul_div_cancel₀ (anchor w σ δ θ z i).positive.ne']
  filter_upwards [actual m] with i h
  rw [h,atTime,sub_add_cancel_left,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]

end Ricci5.Echo
