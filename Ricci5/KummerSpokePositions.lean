import Ricci5.KummerSpokePhysical

/-! # Stability of the choice of a regular patch at finite observation radius -/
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

def Clear (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) (z : Y) : Prop :=
  ∀ᶠ y in joint (p : Filter ℕ) 1 z, (project (place (P y.1) y.2)).1 ∈
    Kummer.exterior AxialFamily.patch

def Chart (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) (z : Y) (r : ℝ) : Prop :=
  ∃ X q, Polar p P X q ∧ flatNorm (r • plane q z) < coreRadius^2

theorem positive_case (m : z ∈ Convey.Zone) (h : Tendsto (fun i => (P i).radius) p (𝓝 r))
    (d : 0 < r) (t : Tendsto (fun i => (P i).pick) p (𝓝 x)) :
    Clear p P z ∨ Chart p P z r := by
  have j : r ≤ ρ (x+r • z.2) := by
    apply le_of_tendsto_of_tendsto h
      (physical.radius.cont.continuousAt.tendsto.comp (t.add (h.smul_const z.2)))
    filter_upwards with i
    exact ((P i).place m.2.le).trans_eq (Outside.same_radius (Outside.close_add (P i).close _).1)
  have v := d.trans_le j
  rcases Outside.everywhere fits v with a₀|⟨b₀,q,d₀,a₀⟩
  · left
    have f : Tendsto (fun y : ℕ × Y => (P y.1).pick+(P y.1).radius • y.2.2)
        (joint p 1 z) (𝓝 (x+r • z.2)) :=
      (t.comp joint_fst).add ((h.comp joint_fst).smul (continuous_snd.continuousAt.tendsto.comp
        (joint_snd.mono_right nhdsWithin_le_nhds)))
    filter_upwards [f.eventually ((Horizon.regular_project v).fst.eventually
      ((Kummer.exterior_open _).eventually_mem a₀))] with y g
    have e := Outside.close_add (P y.1).close ((P y.1).radius • y.2.2)
    rw [place,Outside.project_eq e.1 e.2]
    exact g
  right
  let U := fun n => (P n).radius⁻¹ • (q+lateral ((P n).pick - (x+r • z.2)))
  have u : Tendsto U p (𝓝 (r⁻¹ • (q+lateral (x-(x+r • z.2))))) := by
    have c : Continuous fun y => q + lateral (y-(x+r • z.2)) := by unfold lateral; fun_prop
    exact (h.inv₀ d.ne').smul (c.continuousAt.tendsto.comp t)
  refine ⟨U,_,⟨u,?_⟩,?_⟩
  · intro i
    refine ⟨b₀,?_⟩
    unfold Above
    rw [(P i).close.1]
    exact change_center (show Above _ _ _ from a₀.shift) (P i).positive (P i).pick
  rw [plane,unwind d,smul_inv_smul₀ d.ne']
  exact a₀.small

end Ricci5.Spoke
