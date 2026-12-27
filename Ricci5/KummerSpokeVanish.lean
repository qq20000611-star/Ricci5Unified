import Ricci5.KummerSpokePrice

/-! # Decay on every sequence with bounded reach-to-radius ratio -/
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
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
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

open Outer (physical)
namespace Wide
variable (b : Wide p P) (m : Tendsto (fun i => (B i).l) p (𝓝[>] 0))

theorem size_limit (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) :
    ∃ s, Tendsto (fun i => size (P i)) p (𝓝 s) := by
  obtain ⟨s,_,h⟩ := ultra_compact (p:=p) (u:=fun i => size (P i))
    (isCompact_Icc (a:=0) (b:=3+physical.R))
    (Eventually.of_forall fun i => ⟨(pos (P i)).le,Reading.reach_le (P i).valid.marked _⟩)
  exact ⟨s,h⟩

theorem radius (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) :
    ∃ s ∈ Icc 0 physical.R, Tendsto (fun i => (P i).radius) p (𝓝 s) :=
  ultra_compact isCompact_Icc (Eventually.of_forall fun i => (P i).range)

include b

theorem ratio_limit : ∃ r, Tendsto (fun i => ratio (P i)) p (𝓝 r) := by
  obtain ⟨M,_,d⟩ := b
  obtain ⟨s,_,h⟩ := ultra_compact (p:=p) (u:=fun i => ratio (P i))
    (isCompact_Icc (a:=0) (b:=M)) (d.mono fun i e =>
      ⟨div_nonneg (sq_nonneg _) (P i).positive.le,e⟩)
  exact ⟨s,h⟩

include m

theorem thin : Tendsto (fun i => exposure (P i)) p (𝓝 0) := by
  obtain ⟨s,d⟩ := size_limit p P
  obtain ⟨r,v⟩ := b.ratio_limit
  have l := (((tendsto_nhds_of_tendsto_nhdsWithin m).pow 2).const_mul (constant L))
    |>.mul (d.pow 1986) |>.mul (v.pow 4)
  simp only [expense]
  simpa only [zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_mul] using l

theorem light : Tendsto (fun i => small (P i)) p (𝓝 0) := by
  obtain ⟨s,_,h⟩ := radius p P
  simp only [restore]
  simpa only [zero_mul] using (b.thin m).mul (h.pow 2)

theorem cheap (k : c+1 ≤ 3980) :
    Tendsto (fun i => (Parcel.amp c (.inl (P i)))⁻¹ * small (P i)^2) p (𝓝 0) := by
  obtain ⟨s,d⟩ := size_limit p P
  obtain ⟨r,v⟩ := b.ratio_limit
  obtain ⟨u,_,h⟩ := ultra_compact (p:=p) (u:=fun i => ρ (P i).x)
    (isCompact_Icc (a:=0) (b:=physical.R))
    (Eventually.of_forall fun i => ⟨(P i).valid.regular.le,physical.dist_bound _⟩)
  have y := (tendsto_nhds_of_tendsto_nhdsWithin m).rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 5/4))
  rw [Real.zero_rpow (by norm_num)] at y
  have l := (((y.const_mul (constant L^2)).mul
    (d.rpow_const (Or.inr (sub_nonneg.mpr k)))).mul (v.pow 4)).mul h
  simp only [price]
  simpa only [mul_zero,zero_mul] using l

end Wide

end Ricci5.Spoke
