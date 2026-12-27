import Ricci5.KummerWeightedFamily

/-! # A uniform controlled inverse for a degenerating family of compact problems -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Weighted

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {J S A : Type} {p : Ultrafilter I} {b : Bool}
open AtlasHeat

open SliceHeat
variable {X P G : Type} [TopologicalSpace X] [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Group G] {d : P} {v v' f₁ f₂ : Section X J}

namespace Problem
variable {B₀ : Problem X J G P S α} (B₁ : A → Problem X J G P S α) {a : A}

variable [CompactSpace X] [T2Space X] [Fintype G] [FiniteDimensional ℝ P]

def SolutionBound (B₀ : Problem X J G P S α) (f : Section X J) (N : ℝ) :=
  ∃ d v, v ∈ invariant B₀.action ∧ (∀ x, v (0,x) = 0) ∧
    B₀.D.Solves (f + B₀.drive d + B₀.R v) v ∧ B₀.sample v = 0 ∧ (B₀.test d v).Pass α N

theorem solve (k : Fraction α) (c : (family B₁).Uniform δ C) (m : |(B₁ a).size| ≤ δ)
    (b : (B₁ a).D.Source f₁) (r : f₁ ∈ invariant (B₁ a).action)
    (p : 0 ≤ M) (g : (B₁ a).source f₁ M) : (B₁ a).SolutionBound f₁ (C*M) := by
  let D := B₁ a
  obtain ⟨d,v,s,h,l⟩ := boundary D.linear (D.D.coherent D.compatible) k D.time
    D.symmetry (D.D.forcing b) r (fun d => D.D.forcing (D.valid d)) D.invariantDrive
    (fun d v s h l => rigid B₁ c m s h l) 0
  have x : D.Solves d v f₁ := ⟨s,h,l⟩
  exact ⟨d,v,s,h.zero,D.D.from_atlas h.solution h.strong k,l,c a m (d,v) M p ⟨_,g,x⟩⟩

theorem inverse (k : Fraction α) (h : (family B₁).Rigidity) :
    ∃ δ C, 0 < δ ∧ 0 < C ∧ ∀ a, |(B₁ a).size| ≤ δ → ∀ f M,
      (B₁ a).D.Source f → f ∈ invariant (B₁ a).action → 0 ≤ M → (B₁ a).source f M →
      (B₁ a).SolutionBound f (C*M) := by
  obtain ⟨δ,C,d,u,g⟩ := (family B₁).coercive k h
  exact ⟨δ,C,d,u,fun _ m _ _ => solve B₁ k g m⟩

end Problem

end Ricci5.Weighted
