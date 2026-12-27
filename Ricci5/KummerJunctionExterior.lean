import Ricci5.KummerJunctionLower

/-! # Vanishing for every open-time exterior sample, including moving observation points -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Junction

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open Lens (zoom inspect inspectAll)
open Voyage (Path rad size Vanish)
open Heart (scale gain)
open Kummer.EHBolt Kummer.Forms
variable {z : Y} {x : E} {t r s T M u v : ℝ} {j : J}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L} {σ g : ℕ → ℝ} {X : ℕ → E}
    {q : C2} {b : Bool} {i₀ : Tip} {d₀ : Bool} {f : ∀ i, Focus (w.index i)} {Q : ℕ → C2}

theorem probes (s : Scene L c n) (w : Batch (L:=L) e p n)
    (P : ∀ i, Probe (w.index i)) (m : z.1 ∈ Ioo (0:ℝ) 1) (d : ‖z.2‖ ≤ 2) (j : J) :
    Tendsto (fun i => ((P i).reader c).view (w.U i) j z) p (𝓝 0) := by
  have k := Voyage.probe (w:=w) P m d
  refine (vanishes k s (fun i => (P i).focus) ?_ ?_) j
  · intro i
    have t : (P i).focus.mass ≤ ρ (P i).x := (P i).valid.far
    change _ ≤ 2*ρ ((P i).x + (P i).radius • z.2)
    have l : ρ (P i).x / 2 < ρ ((P i).x + (P i).radius • z.2) :=
      ((P i).valid.separate d).1
    linarith
  intro i
  exact ⟨2*(P i).radius,Optics.displace (P i) (Ioo_subset_Icc_self m) d,
    mul_le_mul_of_nonneg_left ((P i).place d) (by norm_num)⟩

end Ricci5.Junction
