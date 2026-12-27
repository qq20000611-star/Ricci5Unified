import Ricci5.KummerA3VectorCompact

/-! # An unscaled fixed-truncation estimate for an integral row -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
namespace Fibre
open Metric
variable {U E D : Type} [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure U} [IsFiniteMeasure μ]
    [PseudoMetricSpace D] {S : Set D} {c e α : ℝ}

theorem integral_bound (q u : D → C(U,E)) (p : 0 ≤ c) (j : 0 ≤ e)
    (h : ∀ y, BoxBound S α (fun x => q x y) c)
    (g : ∀ y, BoxBound S α (fun x => u x y) e) :
    BoxBound S α (fun x => ∫ y, ⟪q x y,u x y⟫ ∂μ) (2*c*e*μ.real univ) := by
  have k := BoxBound.shell_pairing (q:=fun x y => q x y) (w:=fun x y => u x y)
    (S:=S) (measure_ne_top μ univ) p j
    (fun x _ => (q x).continuous.aestronglyMeasurable)
    (fun x _ => (u x).continuous.aestronglyMeasurable)
    (.of_forall h) (.of_forall g)
  simpa only [setIntegral_univ] using k

theorem integral_difference (q u v : C(U,E)) :
    (∫ y, ⟪q y,u y⟫ ∂μ) - (∫ y, ⟪q y,v y⟫ ∂μ) =
      ∫ y, ⟪q y,(u-v) y⟫ ∂μ := by
  rw [←integral_sub (finite q _) (finite q _)]
  simp only [ContinuousMap.sub_apply,inner_sub_right]

omit [CompactSpace U] [MeasurableSpace U] [BorelSpace U] [InnerProductSpace ℝ E] in
theorem split_values {f : D × U → E × E} (h : BoxBound univ α f e) (z : U) :
    BoxBound S α (fun x => (f (x,z)).1) e ∧
      BoxBound S α (fun x => (f (x,z)).2) e := by
  have k (x y : D) : ‖f (x,z)-f (y,z)‖ ≤ e * dist x y^α := by
    simpa [Prod.dist_eq] using h.diff (x,z) trivial (y,z) trivial
  exact ⟨⟨fun x _ => (norm_fst_le _).trans (h.size (x,z) trivial), fun x _ y _ =>
      (norm_fst_le _).trans (k x y)⟩,
    ⟨fun x _ => (norm_snd_le _).trans (h.size (x,z) trivial),fun x _ y _ =>
      (norm_snd_le _).trans (k x y)⟩⟩

end Fibre

end Ricci5.Kummer.MovingCap
