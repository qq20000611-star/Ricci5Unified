import Ricci5.KummerSurveyAxis

/-! # The physical bolt is negligible whenever the slow scale is bounded by the zoom -/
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
variable (w : Batch (L:=L) e p n) {Y₀ : ℕ → Y}

theorem relative (k : ∀ᶠ i in p, 0 < δ i) (a : ∀ᶠ i in p, (Y₀ i).1 ∈ Icc 0 (w.index i).T)
    (u : ∀ᶠ i in p, base L (Y₀ i).1 (Y₀ i).2 ≤ M * δ i) :
    Tendsto (fun i => Mark.scale ((w.index i).path (Y₀ i).1 (project (Y₀ i).2).2) /
      δ i^2) p (𝓝 0) := by
  have m := (((L.price_zero (d:=1/2) (by norm_num) 1).comp w.small).const_mul 2).mul_const M
  have l := m.pow 2
  rw [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0)] at l
  refine squeeze_zero' (Eventually.of_forall fun i =>
    div_nonneg ((w.index i).valid.ready.band _ _).scale_pos.le (sq_nonneg _)) ?_ l
  filter_upwards [a,k,u] with i t e b
  let F : Focus (w.index i) := ⟨(Y₀ i).1,(Y₀ i).2 0,t⟩
  have v := (div_le_iff₀ F.long).mp F.root_bound
  have p : 0 ≤ 2 * L.price (1/2) 1 (w.index i).l := le_trans
    (div_nonneg (Real.sqrt_nonneg _) F.long.le) F.root_bound
  have h := v.trans (mul_le_mul_of_nonneg_left (F.less.trans b) p)
  change F.mass / δ i^2 ≤ (2 * L.price (1/2) 1 (w.index i).l * M)^2
  rw [←mul_assoc] at h
  have f := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt F.positive.le,mul_pow (_ * M),←div_le_iff₀ (sq_pos_of_pos e)] at f

end Ricci5.Survey
