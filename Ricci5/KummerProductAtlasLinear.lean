import Ricci5.KummerProductAtlasProduct

/-! # Recovery of operator-norm bounds in the coordinate frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

open AtlasHeat Parametrix
variable {g l : Jet Space5} {b : Sharp Space5} {x y : Space5}
  {U W : J → Field} {T α t : ℝ} {z : Y} {i j k : Ix} {c d : J}

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {F G : Y → V} {R : Field} {f : V → X} {P : Y → X}

theorem Mild.linear {I : Type} [Fintype I] (a : Kummer.Residual.Frame X I)
    {F : Y → X →L[ℝ] V} (h : ∀ i, Mild T α (fun y => F y (a.e i)) z) :
    Mild T α F z := by
  let f (v : I → V) := ∑ i, (a.l i).smulRight (v i)
  have s : ContDiff ℝ 1 f := ContDiff.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ X V (a.l i)).contDiff.comp
      (ContinuousLinearMap.proj i : (I → V) →L[ℝ] V).contDiff
  have j : F = f ∘ (fun y i => F y (a.e i)) := by
    funext y
    apply ContinuousLinearMap.ext
    intro x
    simpa only [Function.comp_apply,f,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
      map_sum,map_smul] using (congrArg (F y) (a.expand x)).symm
  rw [j]
  exact (Mild.pi h).comp s.contDiffAt

theorem mild_build {M : Y → Fibre} (k : Fraction α) (h : ∀ c, Local T α (fun y => M y c) z) :
    Mild T α (fun y => build (M y)) z := by
  apply Mild.linear (standard 5)
  intro i
  apply Mild.linear (standard 5)
  intro j
  change Mild _ _ (fun y => build (M y) (unit i) (unit j)) _
  simp only [build_unit]
  exact mild k (h _)

end Ricci5.ProductAtlas
