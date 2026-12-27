import Ricci5.LocalHolderCalculus
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.Holder

/-! Compact support turns the two-point local Hölder bounds on a chart
jet into a single bound on the whole coordinate space. -/
noncomputable section
open Set Function Filter Topology Metric
open scoped NNReal BoundedContinuousFunction CompactlySupported
namespace Ricci5.Analysis
variable {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]

theorem holder_with_of_compact_support {α : ℝ≥0} {f : X → F} (hc : Continuous f)
    (hs : HasCompactSupport f) (hl : ∀ x, HolderNear (α:ℝ) f x) :
    ∃ K : ℝ≥0, HolderWith K α f := by
  classical
  let S := tsupport f
  have loc (x : S) : ∃ U : Set X, x.val∈U ∧ IsOpen U ∧ ∃ C : ℝ≥0,
      ∀ p∈U, ∀ q∈U, dist (f p) (f q)≤(C:ℝ)*dist p q^(α:ℝ) := by
    obtain ⟨U,hn,C,hC,hb⟩ := hl x.val
    exact ⟨interior U,mem_interior_iff_mem_nhds.mpr hn,isOpen_interior,⟨C,hC⟩,
      fun _ hp _ hq => hb _ (interior_subset hp) _ (interior_subset hq)⟩
  choose U mem op C bound using loc
  have cover : S⊆⋃ i, U i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨I,hi⟩ := hs.elim_finite_subcover U op cover
  have sub : S⊆⋃ i : I, U i.val := by
    intro x hx
    obtain ⟨j,m,h⟩ := mem_iUnion₂.mp (hi hx)
    exact mem_iUnion.mpr ⟨⟨j,m⟩,h⟩
  obtain ⟨δ,hd,close⟩ := lebesgue_number_lemma_of_metric hs (fun i : I => op i.val) sub
  let B := (CompactlySupportedContinuousMap.toBoundedContinuousFunction (⟨⟨f,hc⟩,hs⟩ : C_c(X,F)))
  let K : ℝ := (∑ i : I, (C i.val:ℝ))+2*‖B‖/δ^(α:ℝ)
  have pos : 0<δ^(α:ℝ) := Real.rpow_pos_of_pos hd _
  have nn : 0≤K := by dsimp only [K]; positivity
  have one (x y : X) (hx : x∈S) : dist (f x) (f y)≤K*dist x y^(α:ℝ) := by
    have dp := Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) (α:ℝ)
    by_cases hxy : dist x y<δ
    · obtain ⟨i,ins⟩ := close x hx
      have leC : (C i.val:ℝ)≤∑ j : I, (C j.val:ℝ) :=
        Finset.single_le_sum (fun (j : I) _ => (C j.val).coe_nonneg) (Finset.mem_univ i)
      have ck : (C i.val:ℝ)≤K := leC.trans (le_add_of_nonneg_right (div_nonneg (by positivity) pos.le))
      exact (bound i.val _ (ins (mem_ball_self hd)) _ (ins (mem_ball.mpr ((dist_comm y x).trans_lt hxy)))).trans
        (mul_le_mul_of_nonneg_right ck dp)
    · have lo : δ^(α:ℝ)≤dist x y^(α:ℝ) := Real.rpow_le_rpow hd.le (le_of_not_gt hxy) α.coe_nonneg
      have lk : 2*‖B‖/δ^(α:ℝ)≤K := le_add_of_nonneg_left (Finset.sum_nonneg (fun (i : I) _ => (C i.val).coe_nonneg))
      have b1 : ‖f x‖≤‖B‖ := B.norm_coe_le_norm x
      have b2 : ‖f y‖≤‖B‖ := B.norm_coe_le_norm y
      calc
        dist (f x) (f y) ≤ 2*‖B‖ := by rw [dist_eq_norm]; linarith only [norm_sub_le (f x) (f y),b1,b2]
        _ = (2*‖B‖/δ^(α:ℝ))*δ^(α:ℝ) := (div_mul_cancel₀ _ pos.ne').symm
        _ ≤ K*dist x y^(α:ℝ) := mul_le_mul lk lo pos.le nn
  let k : ℝ≥0 := ⟨K,nn⟩
  refine ⟨k,?_⟩
  intro x y
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe,←NNReal.coe_le_coe]
  change dist (f x) (f y)≤K*dist x y^(α:ℝ)
  by_cases hx : x∈S
  · exact one x y hx
  by_cases hy : y∈S
  · simpa only [dist_comm (f x) (f y),dist_comm x y] using one y x hy
  have x0 : f x=0 := image_eq_zero_of_notMem_tsupport hx
  have y0 : f y=0 := image_eq_zero_of_notMem_tsupport hy
  rw [x0,y0,dist_self]
  exact mul_nonneg nn (Real.rpow_nonneg dist_nonneg _)

end Ricci5.Analysis
