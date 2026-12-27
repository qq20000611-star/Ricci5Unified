import Ricci5.KummerMainCapSplit

/-! # Coupled closure with the actual residual as the sole cap forcing input -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

open Residual ALE
open scoped Matrix.Norms.Operator
variable {K F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Triple} {B : Fn} {R : Point → Patch → Blocks} {H C : ℝ}

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X] [LocallyConvexSpace ℝ X]
  {A δ : ℝ} {D : Set X}

def forces {s : Setup} {D : Set X} {l A : ℝ}
    (B : s.states D l A → Fn) (R : s.states D l A → Point → Patch → Blocks)
    (j : s.states D l A) := s.capForce l j.val.2 (B j) (R j)

theorem fixed_cap (t : s.Threshold C H δ l) (d : 12 ≤ H) (h : s.Admits A δ)
    (a : A ∈ Ioc (0:ℝ) s.width)
    (kc : IsCompact D) (cv : Convex ℝ D) (ne : D.Nonempty)
    (update : s.states D l A → D) (ct : Continuous update)
    {B : s.states D l A → Fn} {R : s.states D l A → Point → Patch → Blocks}
    (x : ∀ j, s.ProjectionData l C j.val.2 (B j) (forces B R j))
    (cb : ∀ u ∈ s.domain, Continuous (fun j => B j u))
    (cf : ∀ i, ∀ u ∈ s.domain, Continuous (fun j => forces B R j i u))
    (splits : ∀ j, (update j).val = j.val.1 → ∀ u, ∀ m : u ∈ s.domain,
      ∃ T : Transfer (capZones t.cuts m) K F Blocks,
        Nonempty (CapSplit t.cuts m j.val.2 T (R j u))) :
    ∃ j : s.states D l A, (update j).val = j.val.1 ∧
      s.PhaseEquation l j.val.2 j.val.2 (B j) (s.completeForce (forces B R j)) ∧
      ∀ u ∈ s.domain, R j u = 0 := by
  obtain ⟨j,w,e⟩ := hybrid t h a kc cv ne update ct x cb cf
  have b := s.sector_ball l (s.sector_mono (mul_le_mul_of_nonneg_right a.2 (sq_nonneg l))
    j.property.2)
  refine ⟨j,w,e,fun u m => ?_⟩
  obtain ⟨_,⟨q⟩⟩ := splits j w u m
  exact (eliminate_cap (R:=R j) q d b e).2

end Setup

end Ricci5.Kummer.Main
