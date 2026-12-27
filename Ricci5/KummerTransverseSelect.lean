import Ricci5.KummerTransverseSupport

/-! # Selecting a nonsingular chart at each angle with uniform constants -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

open EguchiHanson EguchiHanson.PeriodForm EguchiHanson.AngularForms.FrameJet
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame
open VolumeRead (opening Profile)
variable {b w : ℝ} {u : Space4} {q : EulerShell} {d : Bool}
  {i j : Fin 4} {p : C2}

def sector (d : Bool) := band ∩ {u | 1/2 ≤ (den d u)^2}

theorem compact_sector (d : Bool) : IsCompact (sector d) :=
  compact.inter_right (isClosed_le continuous_const ((smooth_den d).continuous.pow 2))

def side (x : Space4) : Bool := decide ((den false x)^2 < 1/2)

theorem sector_side (k : u ∈ band) : u ∈ sector (side u) := by
  refine ⟨k,?_⟩
  change 1/2 ≤ (den (side u) u)^2
  by_cases h : (den false u)^2 < 1/2
  · rw [side,decide_eq_true h]
    linarith [poles u]
  rw [side,decide_eq_false h]
  exact le_of_not_gt h

theorem pick_region {f : Bool → Space4 → ι → Kummer.AxisHeat.Field}
    (h : ∀ d u, den d u ≠ 0 → Germ L α (f d) u z) :
    Region L α (fun u => f (side u) u) band z := by
  have e (d : Bool) : Region L α (f d) (sector d) z := by
    apply region (compact_sector d)
    intro p k
    refine h d p ?_
    have v : 1/2 ≤ (den d p)^2 := k.2
    intro b
    rw [b] at v
    norm_num at v
  obtain ⟨D,d,M,m,b⟩ := e false
  obtain ⟨U,l,N,n,c⟩ := e true
  refine ⟨_,inter_mem d l,_,add_nonneg m n,fun u k => ?_⟩
  have v := sector_side k
  dsimp only
  cases a : side u <;> rw [a] at v
  · exact b.mono Subset.rfl inter_subset_left (le_add_of_nonneg_right n) _ v
  · exact c.mono Subset.rfl inter_subset_right (le_add_of_nonneg_left m) _ v

end Ricci5.Transverse
