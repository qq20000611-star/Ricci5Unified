import Ricci5.KummerSurveyControl

/-! # Vanishing of the scaled inhomogeneous term at an observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Survey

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
variable {B : ℝ}
namespace Point
variable (a₀ : Point w σ δ g X z B)
include a₀

theorem datum (m : Timed p 1 (time w.toArchive) (fun i => origin (σ i) (δ i) z) δ (Puncture.mark z))
    (j : J) :
    Tendsto (fun i => g i*δ i^2 * component (w.F i) j (coord σ δ X z i)) p (𝓝 0) := by
  have q : Decays p 1 L.p.α (Optics.window w.toArchive (fun i => origin (σ i) (δ i) z) δ g X true j)
      (Puncture.mark z) := Optics.exterior w.toArchive m one_pos a₀.exterior true j
  obtain ⟨D,u,h⟩ := q.fade
  rw [Metric.tendsto_nhds]
  intro ε k
  filter_upwards [h _ (half_pos k)] with i b
  have v := b _ (mem_of_mem_nhdsWithin (Puncture.in_slab z) u)
  rw [Optics.window,shift] at v
  rw [dist_zero_right,Real.norm_eq_abs,mul_comm (g i)]
  exact lt_of_le_of_lt v (half_lt_self k)

end Point

end Ricci5.Survey
