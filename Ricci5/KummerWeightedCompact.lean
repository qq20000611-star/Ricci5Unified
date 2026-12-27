import Ricci5.KummerWeightedCoercive
import Ricci5.KummerSliceHeatBoundary

/-! # A compact problem with moment feedback and a prescribed finite-dimensional drive -/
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

structure Reader (X J : Type) where
  initial : Bool
  view : Section X J →ₗ[ℝ] J → Field
  law : Coeff J

def Reader.use (a : Reader X J) (v : Section X J) : Sample J := ⟨a.initial,a.view v,a.law⟩

structure Problem (X J G P S : Type) [TopologicalSpace X] [Fintype J] [Group G]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (α : ℝ) where
  size : ℝ
  T : ℝ
  time : 0 < T
  D : Parabolic X J T α
  compatible : D.Compatible
  R : Section X J → Section X J
  linear : LinearFeedback D.atlas R
  action : G → Module.End ℝ (Section X J)
  symmetry : Equivariant D.atlas R action
  drive : P →ₗ[ℝ] Section X J
  valid : ∀ d, D.Source (drive d)
  invariantDrive : ∀ d, drive d ∈ invariant action
  sample : Section X J →ₗ[ℝ] P
  observe : S → Reader X J
  smooth : ∀ v, Strong D.atlas v → ∀ s, ((observe s).use v).SmoothOn
  finite : ∀ v, Strong D.atlas v → ∃ B, ∀ s, ((observe s).use v).Bound α B
  source : Section X J → ℝ → Prop
  trivial : source 0 0
  scale : ∀ f M, source f M → ∀ r > 0, source (r • f) (r*M)

namespace Problem
variable (B₀ : Problem X J G P S α)

def test (d : P) (v : Section X J) : Test J S where
  cost := ‖d‖
  chart s := (B₀.observe s).use v

structure Solves (d : P) (v f : Section X J) : Prop where
  symmetry : v ∈ invariant B₀.action
  equation : Equation B₀.D.atlas B₀.R (f+B₀.drive d) v
  zero : B₀.sample v = 0

theorem multiple (r : ℝ) (p : 0 < r) : Test.Multiple r (B₀.test d v) (B₀.test (r • d) (r • v)) := by
  refine ⟨?_,fun s => ⟨rfl,fun j => ?_⟩⟩
  · simp [test,norm_smul,Real.norm_of_nonneg p.le]
  simp [test,Reader.use]

end Problem

end Ricci5.Weighted
