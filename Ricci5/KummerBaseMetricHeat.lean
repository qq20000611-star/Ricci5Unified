import Ricci5.KummerBaseMetricSymmetric

/-! # The compact equivariant heat theorem for the assembled Kummer background -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BaseMetric

open ProductAtlas Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open Kummer.Residual (Form Space)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
variable {M : Mark.Tensor} {v w : Spin} {x y : E} 
  {S T α t : ℝ} {z : Y}

variable [FlatShape] {p q : FiveManifold} {a b : Site}

open Collar (Fits)
open ProductAtlas.Site

variable {f : Path} {U : Tensor}

open SliceHeat

theorem parabolic (s : Fits S) (h : AdmissiblePeriod T α f) (k : Fraction α) (p : 0 < T) :
    Admissible T α (reference s f) :=
  admissible k p (regular s k p h) (definite s h)

theorem heat (s : Fits S) (h : AdmissiblePeriod T α f) (k : Fraction α) (p : 0 < T)
    (l : Forcing T α U) (m : ProductAtlas.Symmetric U) :
    ∃ W : Tensor, ProductAtlas.Symmetric W ∧ (∀ x, W (0,x) = 0) ∧ RegularField T α W ∧
      Evolves T (reference s f) U W := by
  have a := parabolic s h k p
  have e : Respects T α (fun _ => 0) := by intro W _ g; simp [Set.EqOn]
  have b : LinearFeedback a.atlas.atlas (fun _ => 0) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro ι L V _ r _ z _ _ c
      apply (Uniform.zero L α _).congr
      exact Eventually.of_forall fun _ _ => by simp [AtlasHeat.Frame.view]
    · intro _ _ _ _; simp [Set.EqOn]
    · intro _ _ _; simp [Set.EqOn]
  have j := equivariance a k (symmetric s h) e
  obtain ⟨V,u⟩ := Equation.solve b.toFeedback k p (a.atlas.coherent a.compatible)
    (a.atlas.forcing ((source_iff a).mpr l))
  obtain ⟨W,d,g⟩ := j.average b p u m
  exact ⟨W,d,by simpa using (equation_iff a k).mp g⟩

end Ricci5.BaseMetric
