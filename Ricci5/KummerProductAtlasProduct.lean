import Ricci5.KummerProductAtlasMild

/-! # Finite product and congruence rules for tensor Hölder germs -/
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

omit [NormedSpace ℝ V] [NormedSpace ℝ X] in
theorem Mild.prod (a : Mild T α F z) (b : Mild T α P z) :
    Mild T α (fun y => (F y,P y)) z := by
  refine ⟨a.cont.prodMk_nhds b.cont,?_⟩
  obtain ⟨D,m,C,c,e⟩ := a.osc
  obtain ⟨D',m',C',c',e'⟩ := b.osc
  refine ⟨_,inter_mem m m',C+C',by positivity,?_⟩
  intro x h y j r v w
  rw [Prod.dist_eq,add_mul]
  exact max_le ((e _ h.1 _ j.1 _ v w).trans (le_add_of_nonneg_right (by positivity)))
    ((e' _ h.2 _ j.2 _ v w).trans (le_add_of_nonneg_left (by positivity)))

omit [NormedSpace ℝ V] in
theorem Mild.congr (a : Mild T α F z) (m : z ∈ slab T) (e : F =ᶠ[𝓝[slab T] z] G) :
    Mild T α G z := by
  refine ⟨a.cont.congr_of_eventuallyEq_of_mem e.symm m,?_⟩
  obtain ⟨D,n,C,c,l⟩ := a.osc
  refine ⟨D ∩ {x | F x = G x},inter_mem n e,C,c,?_⟩
  intro x h y k r v w
  rw [←show F x = G x from h.2,←show F y = G y from k.2]
  exact l _ h.1 _ k.1 _ v w

omit [NormedSpace ℝ V] in
theorem Mild.pi {I : Type} [Fintype I] {g : I → Y → V} (a : ∀ i, Mild T α (g i) z) :
    Mild T α (fun y i => g i y) z := by
  refine ⟨continuousWithinAt_pi.mpr fun i => (a i).cont,?_⟩
  choose D m C c e using fun i => (a i).osc
  refine ⟨⋂ i, D i,Filter.iInter_mem.mpr m,∑ i, C i,Finset.sum_nonneg (fun i _ => c i),?_⟩
  intro x h y j r v w
  rw [mem_iInter] at h j
  apply (dist_pi_le_iff (mul_nonneg (Finset.sum_nonneg fun i _ => c i)
    (Real.rpow_nonneg v.le _))).mpr
  intro i
  exact (e i _ (h i) _ (j i) _ v w).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => c i) (Finset.mem_univ i)) (by positivity))

end Ricci5.ProductAtlas
