import Ricci5.KummerSafetyUniform

/-! # Removal of the positivity hypothesis for the actual perturbation ball -/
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

omit [FlatShape] in
theorem eventually_small {W : ℝ → Prop}
    (b : ∀ (p : Ultrafilter ℕ) (u : ℕ → ℝ), Tendsto u p (𝓝[>] 0) →
      (∀ i, ¬W (u i)) → False) : ∀ᶠ l in 𝓝[>] (0:ℝ), W l := by
  classical
  by_contra h
  let r (i : ℕ) := 1/((i:ℝ)+1)
  have k (i : ℕ) : ∃ l, 0 < l ∧ l ≤ r i ∧ ¬W l := by
    obtain ⟨l,a,e⟩ := ((not_eventually.mp h).and_eventually
      (Ioo_mem_nhdsGT (show 0 < r i by unfold r; positivity))).exists
    exact ⟨l,e.1,e.2.le,a⟩
  choose u x y z using k
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have g : Tendsto r p (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (Ultrafilter.of_le _)
  exact b p u (tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun i => (x i).le) y g,
    Eventually.of_forall x⟩) z

theorem safe (e : (L.p.m : ℝ)+1/2 ≤ c+1) (k : 0 ≤ c) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), Rhythm.Safe L c l (budget l) := by
  apply eventually_small
  intro p u g f
  unfold Rhythm.Safe at f
  push Not at f
  choose B r v a w using f
  have l : Tendsto (fun i => (B i).l) p (𝓝[>] 0) := by simp_rw [r]; exact g
  have b (i : ℕ) : Convey.Expanded c (B i) (v i) (budget (B i).l) := by
    rw [r i]
    exact Pond.expanded (a i) (r i)
  obtain ⟨i,h⟩ := (sequence e k l b).exists
  exact w i h

theorem data (e : (L.p.m : ℝ)+1/2 ≤ c+1) (k : 0 ≤ c) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), Cascade.Source L c l (budget l) L.width Rhythm.residual := by
  filter_upwards [Pond.prepared L,safe e k] with l q s using Rhythm.data q s

end Ricci5.Safety
