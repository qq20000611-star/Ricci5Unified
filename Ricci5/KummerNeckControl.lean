import Ricci5.KummerNeckInitial

/-! # Compactness and boundary continuity for rescaled solutions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Neck

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}

variable {f : ∀ i, Focus (w.index i)}
namespace Stretch
variable (k : Stretch w σ δ f b T t)
include k

theorem control (m : z ∈ Pipe.inside b T) (j : J) :
    Puncture.Bound p L.p.α (data w σ δ f j) z :=
  (k.point m).control (k.age.window m.1 m.2.1) j

theorem convergence (m : z ∈ Pipe.inside b T) (j : J) :
    Puncture.Convergence p (data w σ δ f j) z := (k.control m j).converges L.p.holder

theorem cont (j : J) : ContinuousOn (limit p (data w σ δ f j)) (Pipe.area b T) := by
  intro z m
  by_cases g : b = true → 0 < z.1
  · exact (k.convergence ⟨m.1,g,m.2.2⟩ j).regular.value.continuousWithinAt
  push Not at g
  obtain ⟨h,r⟩ := g
  have a : z = (0,z.2) := Prod.ext (le_antisymm r (m.2.1 h)) rfl
  rw [a]
  exact k.boundary h m.2.2 j

theorem estimate (m : z ∈ Pipe.area b T) (j : J) :
    |limit p (data w σ δ f j) z| ≤ ((shrink L ^ 2)⁻¹ * 2^(c+1)) / ‖off z.2‖ := by
  by_cases g : b = true → 0 < z.1
  · have a : z ∈ Pipe.inside b T := ⟨m.1,g,m.2.2⟩
    have v := Puncture.bounds_limit (k.convergence a j) tendsto_const_nhds ((k.point a).growth j)
    simpa only [Outer.radius,sub_zero,pow_one,div_eq_mul_inv] using v.value
  push Not at g
  obtain ⟨h,r⟩ := g
  have a : z = (0,z.2) := Prod.ext (le_antisymm r (m.2.1 h)) rfl
  rw [a,k.start h m.2.2 j,abs_zero]
  positivity

end Stretch

end Ricci5.Neck
