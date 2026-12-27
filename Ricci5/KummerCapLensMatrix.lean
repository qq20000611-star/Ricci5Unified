import Ricci5.KummerCapLensRegular
import Ricci5.KummerLensEnvelope

/-! # Linear frame changes on Hölder spaces and on converging cylinders -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLens

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix Upgrade
open CapRead (realPoint site place entry)
open BaseMetric (lateral height)
variable {p q : C2}
  {x : E} {z : Y} {r s t T α : ℝ}

open Cylinder
variable {D : E →L[ℝ] E} {V H : J → Field} {B : E ≃L[ℝ] E}

def view (D : E →L[ℝ] E) (V : J → Field) (j : J) (z : Y) := assign D (live V z) j

theorem expand (D : E →L[ℝ] E) (V : J → Field) (j : J) (z : Y) :
    view D V j z = ∑ i, ∑ m, D (e j.val.1) i * (V (key i m) z * D (e j.val.2) m) :=
  value_sum _ _ _

theorem view_second (D : E →L[ℝ] E) (p : 0 < T) (h : ∀ j, Second T α (V j) z) (j : J) :
    Second T α (view D V j) z := by
  simp only [show view D V j = _ from funext (expand D V j)]
  apply Second.total p
  intro i
  apply Second.total p
  intro m
  exact (Second.const _).mul ((h _).mul (Second.const _) p) p

theorem view_jet {I : Type*} {l : Filter I} {A : I → E →L[ℝ] E} {F : I → J → Field}
    (p : 0 < T) (k : Fraction α) (a : Tendsto A l (𝓝 D)) (h : ∀ j, JetBound l T α (fun i => F i j) z)
    (j : J) : JetBound l T α (fun i => view (A i) (F i) j) z := by
  have u (i m : Ix) : Tendsto (fun n => A n (e i) m) l (𝓝 (D (e i) m)) :=
    (EuclideanSpace.proj m : E →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp
      ((show Continuous fun L : E →L[ℝ] E => L (e i) by fun_prop).continuousAt.tendsto.comp a)
  change JetBound _ _ _ (fun i y => view (A i) (F i) j y) _
  simp only [expand]
  apply JetBound.total p
  intro i
  apply JetBound.total p
  intro m
  exact (Lens.factors k (u _ _) _ _).mul ((h _).mul (Lens.factors k (u _ _) _ _) p k) p k

theorem linear_pos (B : E ≃L[ℝ] E) {w : Fibre} (a : (ProductAtlas.sq w).PosDef) :
    (ProductAtlas.sq (assign B.toContinuousLinearMap w)).PosDef :=
  BaseMetric.definite_iff.mp (BaseMetric.change_pos B (BaseMetric.definite_iff.mpr a))

end Ricci5.CapLens
