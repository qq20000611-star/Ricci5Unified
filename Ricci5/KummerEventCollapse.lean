import Ricci5.KummerEventRoom
import Ricci5.KummerEventPrice

/-! # Disappearance of every compact bolt on the terminal zooms -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Event

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Survey
variable {l : ℝ}
namespace EndScale
variable (a₀ : EndScale w δ l) (m : z ∈ Puncture.domain (-l^2))
include a₀ m

local notation "xs" => (fun _ : ℕ => axisPt L.z)
local notation "ts" => (fun _ : ℕ => duration L)
local notation "gs" => (fun i => gain c (δ i))
theorem reach_le : ∀ᶠ i in p,
    reach L (coord ts δ xs z i).1 (coord ts δ xs z i).2 ≤ 4*gauge z * δ i := by
  filter_upwards [a₀.pos,a₀.interior m] with i k v
  exact vertex k ⟨v.1.le,v.2.trans (w.index i).bound⟩

theorem mass : Tendsto (fun i => Mark.scale (axis w ts δ xs z i) / δ i^2) p (𝓝 0) := by
  apply relative w (Y₀:=coord ts δ xs z) (M:=4*gauge z) a₀.pos
    ((a₀.interior m).mono fun _ v => Ioo_subset_Icc_self v)
  filter_upwards [a₀.reach_le m] with i b
  exact (le_add_of_nonneg_right (physical.radius.nn _)).trans b

theorem flat : Tendsto (symbol w ts δ xs z) p (𝓝 Horizon.frozen) :=
  Survey.packet (V:=axis w ts δ xs z) (fun i => (w.index i).valid.ready.band _ _)
    ((w.aperture 1 one_pos).mono fun _ h => h _ _) (a₀.mass m) a₀.small a₀.pos m.2 (fun _ => L.z) ts

theorem far : ∀ᶠ i in p, 6*Mark.scale (axis w ts δ xs z i) ≤ ρ (coord ts δ xs z i).2 := by
  have u := ((a₀.mass m).mul a₀.small).const_mul 6
  rw [mul_zero,mul_zero] at u
  filter_upwards [a₀.pos,a₀.radial (z:=z),u.eventually (ge_mem_nhds m.2)] with i q v k
  change _ ≤ ρ (Outside.magnify L.z (duration L) (δ i) z).2
  rw [v,mul_comm (δ i),←div_le_iff₀ q]
  refine le_trans (le_of_eq ?_) k
  field_simp

end EndScale

end Ricci5.Event
