import Ricci5.KummerFluxCoreDecay
import Ricci5.KummerFluxProbeDecay

/-! # Decay on arbitrary families of physical observations -/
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
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
variable {J₀ : ℝ} {P : FiveManifold} {C : ℕ → ℝ}

theorem decay (m : L.p.m = 1000) (w : Run L order p)
    (A : ∀ i, RingAt (w.index i)) (c₀ : Recorded w A C) : Decays p A C := by
  rcases Optics.alternatives p A with ⟨P,h⟩|⟨Q,h⟩
  · have k : Recorded w (fun i => .inl (P i)) C := by
      filter_upwards [h,c₀] with i j v
      rwa [j]
    unfold Decays
    apply (probe_decay m w P k).congr'
    filter_upwards [h] with i j
    rw [j]
  have k : Recorded w (fun i => .inr (Q i)) C := by
    filter_upwards [h,c₀] with i j v
    rwa [j]
  unfold Decays
  apply (inner_decay m w Q k).congr'
  filter_upwards [h] with i j
  rw [j]

theorem upper (m : L.p.m = 1000) (w : Run L order p)
    (A : ∀ i, RingAt (w.index i)) (c₀ : Recorded w A C)
    {u : ℕ → ℝ} {K : ℝ} (k : ∀ᶠ i in p, 0 ≤ u i ∧ u i ≤ K * Parcel.length (A i)) :
    ∀ᶠ i in p, u i * C i ≤ 1 := by
  have d := Tendsto.const_mul K (decay m w A c₀)
  rw [mul_zero] at d
  filter_upwards [k,d.eventually (gt_mem_nhds zero_lt_one)] with i h g
  rcases le_total (C i) 0 with e|e
  · exact (mul_nonpos_of_nonneg_of_nonpos h.1 e).trans zero_le_one
  exact (mul_le_mul_of_nonneg_right h.2 e).trans (by rw [mul_assoc]; exact le_of_lt g)

end Ricci5.Flux

