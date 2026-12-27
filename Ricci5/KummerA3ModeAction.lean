import Ricci5.KummerA3ModeAtlas
import Ricci5.KummerA3Physical

/-! # Boundedness of injection from local scaled modes and axial data -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Type*} {V P Γ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [PseudoMetricSpace P] {α D K : ℝ} {G : Z →L[ℝ] Z}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Q W Δ : Type} [PseudoMetricSpace Q] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {a : Multiplier Z S V P Γ α} {M : Z →L[ℝ] Y}

namespace ModeAtlas
variable (g : ModeAtlas a M Q W Δ D)

theorem source (ha : 0 ≤ α) (i : Δ) (v : Z) :
    BoxBound (g.domain i) α (g.input i v) (g.cost * ‖v‖) := by
  by_cases h : g.active i = true
  · have u := pull_box (a.box v _) ha (mul_nonneg a.ln (norm_nonneg _))
      g.jl _ (g.inside i h) (g.lip i h)
    have w := g.amplitude i h
    have nonneg := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans g.jl) α)
      (mul_nonneg a.ln (norm_nonneg v))
    have k := scaled_box u w.1 (mul_le_mul_of_nonneg_right w.2 nonneg)
    have eq : g.input i v = fun x =>
        (g.change i * a.scale (g.γ i h)) • a.read v (a.point (g.γ i h) (g.project i x)) := by
      funext x
      simp [input,h]
    rw [eq]
    simpa only [cost,Function.comp_def,mul_smul,mul_assoc]
      using k
  have nn := mul_nonneg g.cost_nn (norm_nonneg v)
  refine ⟨?_,?_⟩
  · intro x _
    simpa only [input,dite_eq_right h,norm_zero] using nn
  intro x _ y _
  simp only [input,dite_eq_right h,sub_self,norm_zero]
  exact mul_nonneg nn (by positivity)

def action (ha : 0 ≤ α) (hd : 0 ≤ D) (cost : g.N*(2*D*g.cost) ≤ K) :
    Action M α K where
  P := Q
  V := V
  W := W
  Γ := Δ
  box := g.domain
  input := g.input
  output := g.output
  matrix := g.matrix
  N := g.N
  D := D
  L := g.cost
  nn := g.nn
  dn := hd
  ln := g.cost_nn
  cost := cost
  source := g.source ha
  coefficient := g.mode
  rows := g.rows
  norming := g.norm

end ModeAtlas

end Ricci5.Kummer.MovingCap
