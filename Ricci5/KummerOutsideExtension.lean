import Ricci5.KummerOutsideDistance

/-! # Smooth extension by zero across all exceptional components -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

open AtlasHeat Parametrix
variable {α : ℝ}

theorem off (k : 0 < r) (h : ∀ x : E, ρ x < r → ∀ t, live R (t,x) = 0)
    (n : blowdown P.1 ∉ Kummer.regular) :
    ∀ᶠ Q in 𝓝 P, ∀ t, descend R (t,Q) = 0 := by
  filter_upwards [surrounds k n] with Q m
  intro t
  change down _ _ = _
  rw [down]
  split
  · rename_i e
    let x := (project_onto Q e).choose
    change (frame x).symm (live R (t,x)) = _
    rw [h x (m x (project_onto Q e).choose_spec.2),map_zero]
  rfl

theorem Periodic.extension (d : Periodic R) (c : ∀ j, ContDiff ℝ ∞ (R j))
    (k : 0 < r) (h : ∀ x : E, ρ x < r → ∀ t, live R (t,x) = 0)
    (m : u ∈ A.chart.target) (t : ℝ) (j : J) :
    ContDiffAt ℝ ∞ (A.take (descend R) j) (t,u) := by
  by_cases n : blowdown (A.chart.symm u).1 ∈ Kummer.regular
  · exact d.smooth c m n _ _
  have l : Tendsto (fun z : Y => A.chart.symm z.2) (𝓝 (t,u)) (𝓝 (A.chart.symm u)) :=
    (A.chart.continuousAt_symm m).tendsto.comp continuous_snd.continuousAt.tendsto
  refine (show ContDiffAt ℝ ∞ (fun _ : Y => (0:ℝ)) (t,u) from contDiffAt_const).congr_of_eventuallyEq ?_
  filter_upwards [l.eventually (off k h n)] with z e
  change A.pick _ (descend R (z.1,A.chart.symm z.2)) j = 0
  rw [e,map_zero]; rfl

theorem Periodic.source (d : Periodic R) (c : ∀ j, ContDiff ℝ ∞ (R j))
    (k : 0 < r) (h : ∀ x : E, ρ x < r → ∀ t, live R (t,x) = 0) (l : Fraction α) (T : ℝ) :
    Forcing T α (descend R) :=
  fun _ _ m _ j => Local.c1 l ((d.extension c k h m _ j).of_le (by simp))

end Ricci5.Outside
