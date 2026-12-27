import Ricci5.KummerConveyUniform
import Ricci5.KummerJunctionInverse

/-! # The constrained inverse with a phase independent target set -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Convey

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens Rescaling
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.Terminal Terminal.Mirror Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {B : ℕ → Stage L} {a : Stage L} {i : ℕ}
    {σ δ θ g : ℕ → ℝ} {X : ℕ → E} {z : Y} {t r : ℝ} {j : J} {U : Tensor}

variable {F : Tensor} {v : Outside.Modes n}

theorem multiply (h : a.Reply F v U) (r : ℝ) : a.Reply (r • F) (r • v) (r • U) := by
  refine ⟨h.source.scale r,ProductAtlas.symmetric_iff.mpr
    ((SliceHeat.invariant _).smul_mem _ (ProductAtlas.symmetric_iff.mp h.symmetric)),?_,?_⟩
  · rw [map_smul,←smul_add]
    exact h.heat.smul a.valid.feedback a.cut.pos _
  rw [map_smul,h.sampled,smul_zero]

def Inverse (L : Setup) (n : ℕ) (e : 0 ≤ c+1) (s δ : ℝ) :=
  ∀ a : Stage L, a.size ≤ s → ∀ F M, ProductAtlas.Symmetric F → 0 < M →
    (CapLens.scope e a).data F (M*δ) → ∃ v : Outside.Modes n, ∃ U, a.Reply F v U ∧
      ∀ b : Stage L, b.l = a.l → b.T ≤ a.T → Expanded c b U M

theorem inverse (e : 0 ≤ c+1) (h : (n:ℝ) < c) (k : c < n+1) :
    ∃ s δ, 0 < s ∧ 0 < δ ∧ Inverse L n e s δ := by
  obtain ⟨t,C,o,b,u⟩ := Junction.admissible (L:=L) e h k
  obtain ⟨d,y,w⟩ := uniform L n e
  let j := min d C⁻¹
  have j₀ : 0 < j := lt_min y (inv_pos.mpr b)
  have j₁ : C*j ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (min_le_right _ _) b.le).trans_eq
    exact mul_inv_cancel₀ b.ne'
  refine ⟨min t d,d*j,lt_min o y,mul_pos y j₀,?_⟩
  intro a f F M g m r
  let R := M*d
  have R₀ : 0 < R := mul_pos m y
  have q := (CapLens.scope e a).scale r _ (inv_pos.mpr R₀)
  rw [←mul_assoc M,inv_mul_cancel_left₀ R₀.ne'] at q
  obtain ⟨v,U,l,p,i⟩ := u a (le_min_iff.mp f).1 _ _ (ProductAtlas.symmetric_iff.mpr
    ((SliceHeat.invariant _).smul_mem _ (ProductAtlas.symmetric_iff.mp g))) j₀.le q
  have a₀ := w a (le_min_iff.mp f).2 _ j₀.le (min_le_left _ _) _ _ _ l q
    (p.trans j₁) (fun a => (i a).mono j₁)
  refine ⟨R • v,R • U,?_,fun B n t => ?_⟩
  · simpa only [smul_inv_smul₀ R₀.ne'] using multiply l R
  simpa only [R,mul_inv_cancel_right₀ y.ne'] using (a₀ B n t).scale R₀

end Ricci5.Convey
