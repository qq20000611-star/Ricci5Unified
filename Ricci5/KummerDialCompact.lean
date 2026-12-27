import Ricci5.KummerDialExpense
import Ricci5.KummerDialPolar

/-! # Compact parameters for the complete annular model -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Dial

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
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}

open BaseMetric (lateral height)
open AxialFamily (fits)
open Reading (shrink)
open Outside (Above)
namespace Annulus
variable {P : ∀ i, Probe (B i)} {q q₀ : C2} {b₀ : Tip} {η : ℝ}
    {X : ℕ → C2} {h₀ : ℕ → ℝ}

theorem area_compact (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) :
    ∃ r, Tendsto (fun i => area (P i)) p (𝓝 r) := by
  obtain ⟨r,_,j⟩ := ultra_compact (p:=p) (u:=fun i => (P i).focus.mass/(P i).radius)
    (isCompact_Icc (a:=0) (b:=(shrink L)⁻¹))
    (Eventually.of_forall fun i => ⟨div_nonneg (P i).focus.positive.le (P i).positive.le,
      bounded (P i)⟩)
  exact ⟨r^2,j.pow _⟩

theorem truncated (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) (k : 0 < η) :
    ∃ r, Tendsto (fun i => min (tilt (P i)) η) p (𝓝 r) := by
  obtain ⟨r,_,j⟩ := ultra_compact (p:=p) (u:=fun i => min (tilt (P i)) η)
    (isCompact_Icc (a:=0) (b:=η)) (Eventually.of_forall fun i =>
      ⟨le_min (div_nonneg (sq_nonneg _) (P i).focus.positive.le) k.le,min_le_right _ _⟩)
  exact ⟨r,j⟩

theorem ready (g : Polar p P X q) (m : z ∈ Convey.Zone)
    (h : Tendsto (fun i => factor (P i)) p (𝓝 0)) :
    ∃ η, ∃ l : Shelter.Label, Shelter.Allowed l.1 ∧
      Track p 1 L.p.α (fun i => label (P i) η (X i)) z l ∧
      ∀ᶠ y in joint (p : Filter ℕ) 1 z, Mark.Band (ink (P y.1) y.2).value ∧
        0 < flatNorm (plane (X y.1) y.2) ∧
        Shelter.Far η (ink (P y.1) y.2).value (plane (X y.1) y.2) := by
  obtain ⟨v,k,j⟩ := track (grid h z) m.1
  have d := g.regular m
  let u := 128 * Mark.scale v.value
  let η := (u+1) / flatNorm (plane q z)
  have l : Shelter.Far η v.value (plane q z) := by
    unfold Shelter.Far
    rw [show η=(u+1)/_ from rfl,div_mul_cancel₀ _ d.ne']
    exact lt_add_one _
  have s : 0 < η := div_pos (by unfold u; have := k.scale_pos; positivity) d
  obtain ⟨r,a⟩ := truncated p P s
  obtain ⟨t,b⟩ := area_compact p P
  have f := g.locations z
  refine ⟨η,((r,v,plane q z),t),⟨k,d⟩,
    ((Tracking.const a _ _ _).prod (j.prod f)).prod (Tracking.const b _ _ _),?_⟩
  have x := (((continuous_fst.tendsto _).comp j.limit).prodMk_nhds f.limit).eventually (l.open_at k)
  have c : Continuous flatNorm := by unfold flatNorm; fun_prop
  filter_upwards [x,(c.continuousAt.tendsto.comp f.limit).eventually (lt_mem_nhds d)]
    with y b e using ⟨b.1,e,b.2⟩

end Annulus

end Ricci5.Dial
