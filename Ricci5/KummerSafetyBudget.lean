import Ricci5.KummerRhythmCascade

/-! # The unweighted size of the perturbation on all scales -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Safety

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Outside (duration ρ component project)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open BaseMetric (Definite)
open Microscope (Focus)
variable {L : Setup} [FlatShape] {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {P : FiveManifold} {A : Site}
    {I : Type*} {d : Filter I} {p : Ultrafilter ℕ}

def budget (l : ℝ) := l^((11:ℝ)/4)

omit [FlatShape] in
theorem pos (h : 0 < l) : 0 < budget l := Real.rpow_pos_of_pos h _

omit [FlatShape] in
theorem small : Tendsto (fun l => budget l / l) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have g : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have k := g.rpow_const (p:=(11:ℝ)/4-1) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at k
  apply k.congr'
  filter_upwards [self_mem_nhdsWithin] with l h
  rw [Real.rpow_sub (show 0 < l from h),Real.rpow_one]
  rfl

def constant (L : Setup) (c : ℝ) :=
  (2 / Real.sqrt L.d.floor) * 3^(c+1-((L.p.m:ℝ)+1/2))

omit [FlatShape] in
theorem nn (L : Setup) (c : ℝ) : 0 ≤ constant L c := by
  unfold constant; positivity

theorem mass (e : (L.p.m : ℝ)+1/2 ≤ c+1) (f : Focus a) :
    a.l * f.size^(c+1) ≤ constant L c * f.mass := by
  let v := (L.p.m : ℝ)+1/2
  have v₀ : v ≤ c+1 := e
  have h : 0 < Real.sqrt L.d.floor := Real.sqrt_pos.mpr L.d.floor_pos
  have b : Real.sqrt L.d.floor * a.l * f.size^v ≤ 2*f.mass :=
    (Setup.reference_lower f.mem a.small.le).trans (by linarith [f.comparable.1])
  have k := Real.rpow_le_rpow f.pos.le f.cap (sub_nonneg.mpr v₀)
  calc
    _ = (2/Real.sqrt L.d.floor) * f.size^(c+1-v) *
        (Real.sqrt L.d.floor * a.l * f.size^v / 2) := by
      rw [Real.rpow_sub f.pos]
      have := Real.rpow_pos_of_pos f.pos v
      field_simp
    _ ≤ _ := by
      change _ ≤ (2/Real.sqrt L.d.floor) * 3^(c+1-v) * f.mass
      have := f.pos
      have := a.small
      have l : Real.sqrt L.d.floor * a.l * f.size^v / 2 ≤ f.mass := by linarith
      gcongr

end Ricci5.Safety
