import Ricci5.KummerEchoApproach

/-! # Uniform separation of the bolt and clock scales -/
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

theorem thin (w : GroupData (L:=L) e p n) :
    ∀ᶠ i in p, ∀ f : Focus (w.index i), 192*f.mass ≤ f.extent := by
  have d := ((L.price_zero (d:=1/2) (by norm_num) 1).comp w.small).const_mul 2
  rw [mul_zero] at d
  filter_upwards [d.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/192))] with i a f
  linarith [f.mass_root,(div_le_iff₀ f.long).mp (f.root_bound.trans a)]

def closeProbe (Q : ∀ i, Probe (w.index i)) :=
  ∀ᶠ i in p, (Q i).radius ≤ 48*(Q i).focus.mass

theorem compare {A : Stage L} (q : Probe A) (h : z ∈ slab 1) (d : ‖z.2‖ ≤ 2)
    (k : ∀ f : Focus A, 192*f.mass ≤ f.extent) (e : q.radius ≤ 48*q.focus.mass) :
    let a := Mark.scale (q.current z)
    a ≤ (8*(shrink L)⁻¹)*q.radius ∧ q.radius ≤ 384*a := by
  have g := q.focus.nearby _ (displace q h d) (by linarith [k q.focus])
  have v : q.focus.mass ≤ (shrink L)⁻¹*q.radius := q.valid.far.trans q.scale
  let f := Microscope.sample q.focus q.shift q.radius z (q.valid.maps h)
  change f.mass ≤ _ ∧ _ ≤ 384*f.mass
  constructor <;> linarith [g.1,g.2]

end Ricci5.Echo
