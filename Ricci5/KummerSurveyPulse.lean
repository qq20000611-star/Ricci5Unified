import Ricci5.KummerSurveyEquation

/-! # The control term at the centre of a moving observation -/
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
variable (w : Batch (L:=L) e p n)

theorem pulse_center (d : Scene L c n) (Q : ∀ i, Probe (w.index i)) (j : J) :
    Tendsto (fun i => (Q i).radius^2*(Q i).gain c *
      component (pulse w.toArchive i) j ((Q i).t,(Q i).x)) p (𝓝 0) := by
  let Y₀ := fun i => (Reading.center (w.index i).T (Q i).radius (Q i).t,(0:E))
  have a (i : ℕ) : Y₀ i ∈ slab 1 := Weighted.sub _ (Q i).valid.admits.mark
  obtain ⟨t,f,u⟩ := ultra_compact (p:=p) (u:=fun i => (Y₀ i).1)
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)) (Eventually.of_forall a)
  have k : Tendsto Y₀ p (𝓝[slab 1] (t,0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨u.prodMk_nhds tendsto_const_nhds,Eventually.of_forall a⟩
  obtain ⟨D,m,g⟩ := (Impulse.outer w d Q (z:=(t,0)) f (by norm_num) j).fade
  rw [Metric.tendsto_nhds]
  intro ε h
  filter_upwards [g _ (half_pos h),k.eventually m] with i r b
  have e := r _ b
  rw [load,Impulse.prober] at e
  have v : ((Q i).shift + (Q i).radius^2*(Y₀ i).1,Impulse.posn (Q i) (Y₀ i)) =
      ((Q i).t,(Q i).x) := (Q i).valid.admits.reconstruct (Q i).x
  rw [v] at e
  rw [dist_zero_right,Real.norm_eq_abs]
  exact e.trans_lt (half_lt_self h)

end Ricci5.Survey
