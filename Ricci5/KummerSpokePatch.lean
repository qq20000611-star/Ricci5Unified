import Ricci5.KummerSpokePositions

/-! # The exterior patch dichotomy and joint regularity of its coordinates -/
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

open Outside (Above project)
open Outer (physical)
open Dial.Annulus (Polar)
open AxialFamily (fits)
open Horizon.Zone (unwind change_center)

theorem positions (m : z ∈ Convey.Zone) (h : Tendsto (fun i => (P i).radius) p (𝓝 r))
    (d : 0 ≤ r) : Clear p P z ∨ Chart p P z r := by
  rcases d.eq_or_lt with rfl|l
  · obtain ⟨X,q,k⟩ := Dial.Annulus.extract p P
    refine Or.inr ⟨X,q,k,?_⟩
    rw [zero_smul,show flatNorm 0 = 0 by simp [flatNorm]]
    exact sq_pos_of_pos coreRadius_pos
  obtain ⟨x,_,t⟩ := ultra_compact (p:=p) (u:=fun i => (P i).pick) (isCompact_closedBall _ _)
    (Eventually.of_forall fun i => (P i).compact_pick)
  exact positive_case m h l t

theorem nearby (m : z ∈ Convey.Zone) (h : Tendsto (fun i => (P i).radius) p (𝓝 r))
    (d : Polar p P X q) (e : flatNorm (r • plane q z) < coreRadius^2) :
    ∀ᶠ y in joint (p : Filter ℕ) 1 z,
      0 < flatNorm (plane (X y.1) y.2) ∧
      flatNorm ((P y.1).radius • plane (X y.1) y.2) < coreRadius^2 := by
  have f : Continuous flatNorm := by unfold flatNorm; fun_prop
  have t := (d.locations z).limit
  exact ((f.continuousAt.tendsto.comp t).eventually (lt_mem_nhds (d.regular m))).and
    ((f.continuousAt.tendsto.comp ((h.comp joint_fst).smul t)).eventually (gt_mem_nhds e))

theorem label_converges (m : z ∈ Convey.Zone) (e : L.p.m = 1000)
    (h : Tendsto (fun i => (P i).radius) p (𝓝 r)) (d : Polar p P X q) :
    ∃ w : Bearing.Point, 0 < flatNorm w.2.2 ∧
      Track p 1 L.p.α (fun i => label (P i) (X i)) z w := by
  obtain ⟨v,k⟩ := track e m h
  exact ⟨(_,v,plane q z),d.regular m,(Tracking.const ((h.pow 2).div_const AxialFamily.patch)
    _ _ _).prod (k.prod (d.locations z))⟩

end Ricci5.Spoke
