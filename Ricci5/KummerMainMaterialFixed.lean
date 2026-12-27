import Ricci5.KummerMainCompensated

/-! # Eliminating all three feedback multipliers at a coupled fixed point -/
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

open Recenter VolumeRead EguchiHanson
open Residual
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I}
  {E : Triple} {K : Family} {N : Point → Recenter.Slice} {G : Fin 3 → Fn}

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X] [LocallyConvexSpace ℝ X]
  {A δ C H : ℝ} {D : Set X}

theorem material_fixed (t : s.Threshold C H δ l) (c : 0 ≤ C) (h : s.Admits A δ)
    (a : A ∈ Ioc (0:ℝ) s.width)
    (kc : IsCompact D) (cv : Convex ℝ D) (ne : D.Nonempty)
    (update : s.states D l A → D) (ct : Continuous update)
    (ξ : Frame Space4 I) (W : Set Point)
    (data : s.states D l A → Family) (remainder : s.states D l A → Point → Recenter.Slice)
    (forcing : s.states D l A → Fin 3 → Fn)
    (parity : ∀ j i, s.Symmetric (forcing j i))
    (bound : ∀ j i, s.CapBound l j.val.2 (forcing j i) C)
    (cf : ∀ i, ∀ u ∈ s.domain, Continuous (fun j => forcing j i u))
    (link : ∀ j, (update j).val = j.val.1 → ∀ u ∈ W, u ∈ s.domain ∧
      (data j).phase u = s.period l j.val.2 u ∧
      Admissible (magnitude (s.period l j.val.2 u)) (remainder j u) ∧
      (data j).Solves ξ (remainder j u - s.baseline l j.val.2 0 u) u ∧
      ∀ i, forcing j i u = s.correction l j.val.2 (data j) (remainder j) i u) :
    ∃ j : s.states D l A, (update j).val = j.val.1 ∧
      s.PhaseEquation l j.val.2 j.val.2 0 (s.completeForce (forcing j)) ∧
      ∀ u ∈ W, (data j).interior ξ u = remainder j u - s.baseline l j.val.2 0 u := by
  have r := t.cuts.pos
  have b : ∀ j : s.states D l A, s.ProjectionData l C j.val.2 0 (forcing j) :=
    fun j => ⟨stopped_drift (by unfold outerRadius; positivity),parity j,bound j⟩
  obtain ⟨j,m,e⟩ := hybrid t h a kc cv ne update ct b (fun _ _ => continuous_const) cf
  have f := s.sector_ball l (s.sector_mono (mul_le_mul_of_nonneg_right a.2 (sq_nonneg l))
    j.property.2)
  refine ⟨j,m,e,fun u k => ?_⟩
  obtain ⟨d,x,p,g,q⟩ := link j m _ k
  exact released d r f x p g q e

end Setup

end Ricci5.Kummer.Main
