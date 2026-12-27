import Ricci5.KummerCoreComponents
import Ricci5.KummerShellComponents
import Ricci5.KummerWindowComponents
import Ricci5.KummerNearTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! For the weight of a rough-Laplacian source, all scalar value tests
are redundant up to a constant independent of the background. This
also controls every difference quotient at a fixed relative separation. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder

variable {ν α θ : ℝ}

theorem uniform_value_tests (lo : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : BackgroundScale} {u : OneForm} {B : ℝ},
      0 ≤ B → atWeight (geometry P) (ν+2) u B → ValueTests P ν (C*B) u := by
  obtain ⟨G,hg,core⟩ := uniform_core_components lo
  obtain ⟨H,_,shell⟩ := uniform_shell_components lo
  obtain ⟨D,_,win⟩ := uniform_window_components lo
  refine ⟨max G (max H D),hg.trans_le (le_max_left _ _),?_⟩
  intro P u B hB w c h hh le ok j x hx
  cases c with
  | core b i p =>
    rw [rowWeight,one_mul]
    exact (core hB w hh le ok j x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  | shell b i r z =>
    rw [rowWeight,one_mul]
    exact (shell hB w hh le ok j x hx).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hB)
  | window t =>
    rw [rowWeight,show 1 - -(ν+1) = ν+2 by ring]
    exact (win hB w hh le ok j x hx).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hB)

/-- Pointwise size and short-pair tests may be bounded separately.
Only the pointwise constant is enlarged when passing to all tests. -/
theorem uniform_tests_of_near (lo : 0 < ν) (ha : 0 ≤ α) (ht : 0 < θ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P : BackgroundScale} {u : OneForm} {B F : ℝ},
      0 ≤ B → atWeight (geometry P) (ν+2) u B → NearTests P ν α θ F u →
      TestBound P ν α (max (C*B) F) u := by
  obtain ⟨D,hD,value⟩ := uniform_value_tests lo
  let C := max 1 (max D (2*D/θ^α))
  have one : 1 ≤ C := le_max_left _ _
  refine ⟨C,one,?_⟩
  intro P u B F hB w h
  have first : B ≤ max (C*B) F :=
    (le_mul_of_one_le_left hB one).trans (le_max_left _ _)
  refine ⟨hB.trans first,fun y => (w y).trans first,?_⟩
  apply ForcingBound.mono ((value hB w).charts h ha ht (mul_nonneg hD.le hB))
  apply max_le
  · exact (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hB).trans
      (le_max_left (C*B) F)
  · refine max_le (le_max_right _ _) ?_
    rw [show 2 * (D*B) / θ^α = 2*D / θ^α * B by ring]
    exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hB).trans
      (le_max_left (C*B) F)

end Ricci5.Kummer.RealGeometry
