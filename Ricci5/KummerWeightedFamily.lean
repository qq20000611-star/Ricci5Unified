import Ricci5.KummerWeightedCompact

/-! # The family of controlled equations and its exact homogeneity -/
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

theorem Solves.smul (u : B₀.Solves d v f₁) (r : ℝ) : B₀.Solves (r • d) (r • v) (r • f₁) := by
  refine ⟨(invariant _).smul_mem _ u.symmetry,?_,by rw [map_smul,u.zero,smul_zero]⟩
  rw [map_smul,←smul_add]
  exact u.equation.smul B₀.linear B₀.time r

def family : Family A (P × Section X J) J S α where
  size a := (B₁ a).size
  test a x := (B₁ a).test x.1 x.2
  solution a x M := ∃ f, (B₁ a).source f M ∧ (B₁ a).Solves x.1 x.2 f
  smooth := by
    rintro a x M ⟨f,_,e⟩
    exact (B₁ a).smooth _ e.equation.strong
  finite := by
    rintro a x M ⟨f,_,e⟩
    obtain ⟨B,h⟩ := (B₁ a).finite _ e.equation.strong
    exact ⟨max ‖x.1‖ B,le_max_left _ _,fun s => (h s).mono (le_max_right _ _)⟩
  scale := by
    rintro a x M ⟨f,g,e⟩ r t
    exact ⟨(r • x.1,r • x.2),⟨_,(B₁ a).scale _ _ g r t,e.smul r⟩,(B₁ a).multiple r t⟩

theorem rigid (k : (family B₁).Uniform δ C) (m : |(B₁ a).size| ≤ δ)
    (h : v ∈ invariant (B₁ a).action)
    (b : Equation (B₁ a).D.atlas (B₁ a).R ((B₁ a).drive d) v)
    (w : (B₁ a).sample v = 0) : d = 0 := by
  have t : (B₁ a).Solves d v 0 := ⟨h,by rwa [zero_add],w⟩
  have r : ‖d‖ ≤ C*0 := (k a m (d,v) 0 le_rfl ⟨_,(B₁ a).trivial,t⟩).1
  exact norm_le_zero_iff.mp (by simpa using r)

end Problem

end Ricci5.Weighted
