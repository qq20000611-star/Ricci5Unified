import Ricci5.KummerSurveyAxis

/-! # Convergence of the normalized background outside the twisting radius -/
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
variable {V : ℕ → Spin}

omit [FlatShape] in
theorem reduced (q : ∀ i, Mark.Band (V i)) (a : ∀ᶠ i in p, Mark.scale (V i) < 1)
    (h : Tendsto (fun i => Mark.scale (V i) / δ i^2) p (𝓝 0)) :
    Tendsto (fun i => (δ i^2)⁻¹ • V i) p (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  rw [Pi.zero_apply,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [a] with i u
  rw [Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (δ i))),←div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have k := PeriodFrame.magnitude_sq (V i)
  rw [PeriodFrame.horizontal_sq,←(q i).sq] at k
  have b : |V i j| ≤ Mark.scale (V i)^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [sq_abs]
    fin_cases j <;> norm_num <;> linarith [sq_nonneg (V i 0),sq_nonneg (V i 1),sq_nonneg (V i 2)]
  nlinarith [(q i).scale_pos]

omit [FlatShape] in
theorem watch {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℕ → Y → V} {v : V}
    (m : Y) (k : m ∈ slab 1) (h : Tracking.Track p 1 (1/2) F m v) :
    Tendsto (fun i => F i m) p (𝓝 v) := by
  have j : Tendsto (fun _ : ℕ => m) p (𝓝[slab 1] m) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => k⟩
  exact h.limit.comp (tendsto_id.prodMk j)

theorem packet (q : ∀ i, Mark.Band (V i)) (a : ∀ᶠ i in p, Mark.scale (V i) < 1)
    (h : Tendsto (fun i => Mark.scale (V i) / δ i^2) p (𝓝 0))
    (f : Tendsto δ p (𝓝 0)) (k : ∀ᶠ i in p, 0 < δ i)
    (r : 0 < Outer.radius 0 z) (θ σ : ℕ → ℝ) :
    Tendsto (fun i => Horizon.packet fits (V i) (origin (σ i) (δ i) z) (δ i)
      (axisPt (θ i)) (Puncture.mark z)) p (𝓝 Horizon.frozen) := by
  let m := Puncture.mark z
  have d : Horizon.Zone p 1 (1/2) δ (fun i _ => V i) m :=
    ⟨⟨by norm_num,by norm_num⟩,k,Eventually.of_forall (fun _ => q _),h.comp joint_fst,
      Tracking.const (reduced q a h) _ _ _⟩
  have u : 0 < flatNorm (0+BaseMetric.lateral m.2) := by
    rw [zero_add,lateral_eq m]
    exact sq_pos_of_pos r
  have v := d.annulus (X:=fun i => axisPt (θ i)) (q₀:=fun _ => 0) (q:=0) fits (fun i => origin (σ i) (δ i) z)
    (nearby (z:=m) f k r θ 1) (Eventually.of_forall fun i =>
      ⟨0,above (θ i) (δ i)⟩) f tendsto_const_nhds u
  have w := watch m (Puncture.in_slab z) v
  unfold Horizon.fieldJet at w
  exact w

end Ricci5.Survey
