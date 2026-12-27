import Ricci5.KummerMainProjection
import Ricci5.KummerMainHybrid

/-! # A fixed slab with pointwise transfer and three actual multiplier directions -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

open Residual

namespace Assembly
variable {J K E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : J → Zone}
    {T : Transfer z K E F} {R P W : J → F} {S : K → E}

variable {s : Setup} {l : ℝ} {U : Setup.Triple} {B : Fn} {G : Fin 3 → Fn}
   {u : Point} {C δ H : ℝ}

/-- Comparison of the tests and the core-supported multipliers is needed
only in the three diagonal modes. No equation R=0 is prescribed. -/
structure Slice (s : Setup) (l : ℝ) (U : Setup.Triple) (B : Fn) (G : Fin 3 → Fn)
    (u : Point) (T : Transfer z K E F) (R : J → F) where
  P : J → F
  S : K → E
  Λ : Period
  μ : Setup.Triple
  Q : (J → F) →ₗ[ℝ] Period
  insertMode : Period →ₗ[ℝ] (J → F)
  matrix : Matrix (Fin 3) (Fin 3) ℝ
  normalization : ℝ
  positive : 0 < normalization
  comparison : ∀ i j, |matrix i j - (if i = j then normalization else 0)| ≤ normalization/6
  tests : ∀ v, Q (insertMode v) = matrix.mulVec v
  support : ∀ v, Supported (fun i => (z i).Core) (insertMode v)
  exterior : ∀ i, (z i).Far → R i = T.lift S i
  outer : ∀ y, S y + T.exteriorError R S P y = 0
  inner : ∀ i, P i + T.interiorError R S P i = insertMode Λ i
  jets : ∀ j, Terminal.Classical s.slab (μ j)
  moment : ∀ v ∈ s.domain, ∀ j, μ j .v v = 0
  projection : Q R = diffusion s.slab B u (s.field l U + μ) - fun j => G j u

theorem Slice.zero (w : Slice s l U B G u T R) (a : u ∈ s.domain)
    (e : s.PhaseEquation l U U B (s.completeForce G)) : w.Λ = 0 ∧ R = 0 := by
  have t : (fun j => s.completeForce G j u) = (fun j => G j u) :=
    funext fun j => s.extend_eq (G j) a
  refine eliminate (Q:=w.Q) a e w.exterior w.outer w.inner (w.support w.Λ) w.jets w.moment ?_ ?_
  · rw [t]
    exact w.projection
  intro v h
  rw [w.tests] at h
  exact near_diagonal w.positive w.comparison h

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [T2Space X] [LocallyConvexSpace ℝ X]

theorem simultaneous {A : ℝ} {D : Set X} (t : s.Threshold C H δ l) (h : s.Admits A δ)
    (a : A ∈ Ioc (0:ℝ) s.width)
    (kc : IsCompact D) (cv : Convex ℝ D) (ne : D.Nonempty)
    (update : s.states D l A → D) (ct : Continuous update)
    {B : s.states D l A → Fn} {G : s.states D l A → Fin 3 → Fn}
    (x : ∀ j, s.ProjectionData l C j.val.2 (B j) (G j))
    (cb : ∀ u ∈ s.domain, Continuous (fun j => B j u))
    (cf : ∀ i, ∀ u ∈ s.domain, Continuous (fun j => G j i u))
    (res : s.states D l A → Point → J → F)
    (slices : ∀ j, (update j).val = j.val.1 → ∀ u ∈ s.domain,
      ∃ (z : J → Zone) (T : Transfer z K E F),
        Nonempty (Slice s l j.val.2 (B j) (G j) u T (res j u))) :
    ∃ j : s.states D l A, (update j).val = j.val.1 ∧
      s.PhaseEquation l j.val.2 j.val.2 (B j) (s.completeForce (G j)) ∧
      ∀ u ∈ s.domain, res j u = 0 := by
  obtain ⟨j,k,e⟩ := Setup.hybrid t h a kc cv ne update ct x cb cf
  refine ⟨j,k,e,fun u i => ?_⟩
  obtain ⟨_,_,⟨w⟩⟩ := slices j k u i
  exact (w.zero i e).2

end Assembly

end Ricci5.Kummer.Main
