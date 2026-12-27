import Ricci5.KummerRescalingTransform

/-! # Covering the low-radius part of a cap by the two affine measurements -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rescaling

open Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix Cylinder Upgrade Optics
variable {I : Type*} {l : Filter I} {T α : ℝ} {x : E} {z : Y} {b : Bool}
variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : I → E → V} {G : I → E → W} {v : V} {w : W} {d : I → V} {k : V → W}

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open Reading Panel CapLens
open BaseMetric (height lateral)
open Microscope (atTime angle)
open CapScale (dilate)
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {j : J} {p : Ultrafilter ℕ} {e : 0 ≤ c+1}
    {σ δ g₀ θ R : ℕ → ℝ} {a u r s t κ : ℝ} {q q' : C2} {H : ℕ → E → C2}
    {i₀ : Tip} {d₀ : Bool}

variable {W₀ : GroupData (L:=L) e p n}
variable (m : Anchor W₀ T σ δ θ g₀ z r)

omit [FlatShape] in
theorem lower (q : C2) : ‖q.2‖ ≤ radiusSq q := by
  exact le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (Complex.normSq_nonneg _))

theorem other (h : radiusSq q ≤ 1) (e : ¬ ‖q‖ < 4) :
    q.1 ≠ 0 ∧ ‖affineChange q‖ < 4 := by
  have a : 4 ≤ ‖q.1‖ := by
    rw [Prod.norm_def,not_lt,le_max_iff] at e
    exact e.resolve_right (by linarith [lower q])
  have m : q.1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have j := lower (affineChange q)
  rw [radiusSq_change m] at j
  refine ⟨m,?_⟩
  rw [Prod.norm_def,max_lt_iff]
  refine ⟨?_,by linarith⟩
  change ‖q.1⁻¹‖ < _
  rw [norm_inv]
  exact lt_of_le_of_lt (inv_le_one_of_one_le₀ (by linarith : 1 ≤ ‖q.1‖)) (by norm_num)

include m in
theorem Anchor.small (h : Profile p z.2 H q) (a : radiusSq q ≤ 1) (i₀ : Tip) (d₀ : Bool) :
    Estimate W₀ T σ δ θ g₀ (mass W₀ σ δ θ z) H i₀ d₀ z := by
  by_cases j : ‖q‖ < 4
  · exact m.central h j i₀ d₀
  obtain ⟨u,b⟩ := other a j
  have k := Reframe.swap_smooth u
  have d := m.central (h.comp k) b i₀ (!d₀)
  apply d.pull m.pos (h.derivative k)
  intro b
  filter_upwards [chart_entry (collapse W₀ σ δ θ z) h T,
    (h.jointly T).eventually (continuousAt_fst.eventually_ne u)] with y f l
  exact Reframe.switch (Rescaling.positive W₀ _ _ _ _ _) f l i₀ d₀ _ _ _

end Ricci5.Rescaling
