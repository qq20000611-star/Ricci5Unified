import Ricci5.KummerEchoThin

/-! # Anchor for observations within the support scale -/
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

open Outside (Above ρ component)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral)
open Kummer.Terminal Terminal.Mirror
variable {X : ℕ → E} {H : ℕ → E → C2} {q : C2}

variable (P₀ : ∀ i, Probe (w.index i))

theorem close_anchor (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2) (u : closeProbe P₀) :
    ∃ r, Anchor w 1 (fun i => (P₀ i).shift) (fun i => (P₀ i).radius)
      (fun i => (P₀ i).x 0) (fun i => (P₀ i).gain c) z r := by
  let σ := fun i => (P₀ i).shift
  let δ := fun i => (P₀ i).radius
  let θ := fun i => (P₀ i).x 0
  let R := mass w σ δ θ z
  have b : ∀ᶠ i in p, R i ≤ 8*(shrink L)⁻¹*δ i ∧ δ i ≤ 384*R i := by
    filter_upwards [u,thin w] with i l j
    exact compare (P₀ i) h d j l
  apply Rescaling.extract (θ:=θ) one_pos (timed_probe w P₀ h)
  · exact ⟨8*(shrink L)⁻¹,by have := shrink_pos L; positivity,b.mono fun _ h => h.1⟩
  · exact ⟨384,b.mono fun _ h => h.2⟩
  refine ⟨((shrink L)⁻¹*384)*(3:ℝ)^(c+1),?_⟩
  filter_upwards [b] with i j
  let q := P₀ i
  have v := enlarge_size _ _ (displace q h d)
  change clock L σ δ θ z i ≤ base L q.t q.x + 2*(2*q.radius) at v
  change |q.gain c * clock L σ δ θ z i ^ (c+1) / R i| ≤ _
  rw [mul_div_assoc,Probe.gain,Reading.weight,inv_div]
  refine Optics.cost e q.valid.regular.le (reach_pos _ _ q.valid.regular)
    (show 0 ≤ clock L σ δ θ z i from Real.sqrt_nonneg _) (positive w _ _ _ _ _) ?_ ?_ (by norm_num)
  · rw [mul_assoc]
    exact q.scale.trans (mul_le_mul_of_nonneg_left j.2 (inv_pos.mpr (shrink_pos L)).le)
  unfold Reading.reach
  linarith [base_nonneg L q.t q.x,q.large,q.positive]

end Ricci5.Echo
