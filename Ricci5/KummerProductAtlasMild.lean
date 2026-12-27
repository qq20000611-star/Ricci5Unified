import Ricci5.KummerProductAtlasMetric

/-! # Hölder germs with values in a normed space -/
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

structure Mild (T α : ℝ) (F : Y → V) (z : Y) : Prop where
  cont : ContinuousWithinAt F (slab T) z
  osc : ∃ D ∈ 𝓝[slab T] z, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ∈ D, ∀ y ∈ D, ∀ r : ℝ, 0 < r → Near x y r → dist (F y) (F x) ≤ C * r^α

theorem mild (k : Fraction α) (a : Local T α R z) : Mild T α R z := by
  refine ⟨a.cont k,?_⟩
  obtain ⟨D,m,C,c,_,e⟩ := a
  exact ⟨D,m,C,c,fun _ h _ q _ r w => (Real.dist_eq _ _).trans_le (e h q r w)⟩

theorem Mild.scalar (a : Mild T α R z) : Local T α R z := by
  obtain ⟨D,m,C,c,e⟩ := a.osc
  have h : ∀ᶠ x in 𝓝[slab T] z, |R x| < |R z|+1 :=
    a.cont.abs.eventually (gt_mem_nhds (by linarith))
  exact Local.of_bounds (M:=|R z|+1) (N:=C) (fun _ h => h.2.le)
    (fun _ p _ q r v w => (Real.dist_eq _ _).symm.trans_le (e _ p.1 _ q.1 r v w))
    (inter_mem m (show {x | |R x| < |R z|+1} ∈ _ from h))

theorem Mild.comp (a : Mild T α F z) (d : ContDiffAt ℝ 1 f (F z)) : Mild T α (f ∘ F) z := by
  refine ⟨d.continuousAt.comp_continuousWithinAt a.cont,?_⟩
  obtain ⟨K,S,m,g⟩ := d.exists_lipschitzOnWith
  obtain ⟨D,j,C,c,e⟩ := a.osc
  refine ⟨D ∩ (F ⁻¹' S),inter_mem j (a.cont m),K*C,by positivity,?_⟩
  intro x h y w r v l
  exact (g.dist_le_mul _ w.2 _ h.2).trans
    ((mul_le_mul_of_nonneg_left (e _ h.1 _ w.1 _ v l) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)

end Ricci5.ProductAtlas
