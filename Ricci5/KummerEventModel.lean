import Ricci5.KummerEventCollapse

/-! # Punctured heat models with the full critical growth rate -/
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
theorem point : Survey.Point w ts δ gs xs z (4^(c+1)*gauge z^(c+1)) := by
  refine ⟨m.2,a₀.pos,a₀.interior m,a₀.radial,a₀.far m,?_⟩
  filter_upwards [a₀.pos,a₀.radial (z:=z),a₀.reach_le m] with i q v b
  change ρ (coord ts δ xs z i).2 = _ at v
  have a : 0 < ρ (coord ts δ xs z i).2 := v.symm ▸ mul_pos q m.2
  rw [price,Reading.weight,v,←Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (Outer.gauge_nonneg _)]
  exact exact_weight e q m.2 (reach_pos _ _ a) b

omit m in
theorem model (h : Scene L c n) (j : J) :
    Puncture.Model p L.p.α (-l^2) 0 c ((shrink L ^ 2)⁻¹ * 4^(c+1)) (Survey.value w ts δ gs xs j) := by
  refine ⟨by have := shrink_pos L; positivity,le_rfl,e,
    fun _ m => (a₀.point m).control (a₀.timed m) j,
    fun _ m => (a₀.point m).defect h (a₀.timed m) (a₀.flat m) j,?_⟩
  intro u v
  refine ⟨_,?_,(a₀.point v).growth j⟩
  rw [zero_add,mul_assoc]
  exact tendsto_const_nhds

end EndScale

end Ricci5.Event
