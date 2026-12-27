import Ricci5.KummerCompactRowBounds
import Ricci5.KummerLocalHolderFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A family with uniform local Hölder estimates has a single constant on a
compact set. Slicing the set by a fixed chart parameter then controls every
admissible cube with that same constant. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Concentration
open Schauder RealGeometry.Localize

/-- A finite subcover gives a uniform bound for values and for close pairs.
For the other pairs the value bound suffices by the Lebesgue number estimate. -/
theorem compact_family_bounds {X F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup F]
    {K : Set X} (hK : IsCompact K) {f : ℕ → X → F} {α : ℝ}
    (hf : ∀ z ∈ K, UniformHolderNear α f z) (ha : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ n, ∀ x ∈ K, ‖f n x‖ ≤ B) ∧
      ∀ n, ∀ x ∈ K, ∀ y ∈ K, dist (f n x) (f n y) ≤ B * dist x y ^ α := by
  classical
  have loc (z : K) : ∃ U : Set X, z.val ∈ U ∧ IsOpen U ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ x ∈ U, ‖f n x‖ ≤ C) ∧
      ∀ n, ∀ x ∈ U, ∀ y ∈ U, dist (f n x) (f n y) ≤ C * dist x y ^ α := by
    obtain ⟨U,hU,B,C,hc,b,d⟩ := hf z.val z.property
    refine ⟨interior U,mem_interior_iff_mem_nhds.mpr hU,isOpen_interior,max B C,
      hc.trans (le_max_right _ _),?_,?_⟩
    · exact fun n x hx => (b n x (interior_subset hx)).trans (le_max_left _ _)
    · exact fun n x hx y hy => (d n x (interior_subset hx) y (interior_subset hy)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  choose U mem op C nn val diff using loc
  have cover : K ⊆ ⋃ i, U i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨I,hi⟩ := hK.elim_finite_subcover U op cover
  have sub : K ⊆ ⋃ i : I, U i.val := by
    intro x hx
    obtain ⟨j,m,h⟩ := mem_iUnion₂.mp (hi hx)
    exact mem_iUnion.mpr ⟨⟨j,m⟩,h⟩
  obtain ⟨δ,hd,close⟩ := lebesgue_number_lemma_of_metric hK (fun i : I => op i.val) sub
  let D := ∑ i : I, C i.val
  have dn : 0 ≤ D := Finset.sum_nonneg (fun i _ => nn i.val)
  have leD (i : I) : C i.val ≤ D :=
    Finset.single_le_sum (fun (j : I) _ => nn j.val) (Finset.mem_univ i)
  have bd (n : ℕ) (x : X) (hx : x ∈ K) : ‖f n x‖ ≤ D := by
    obtain ⟨i,ins⟩ := close x hx
    exact (val i.val n x (ins (mem_ball_self hd))).trans (leD i)
  let B := max D (2 * D / δ ^ α)
  have db : D ≤ B := le_max_left _ _
  have bn := dn.trans db
  refine ⟨B,bn,fun n x hx => (bd n x hx).trans db,?_⟩
  intro n x hx y hy
  by_cases hxy : dist x y < δ
  · obtain ⟨i,ins⟩ := close x hx
    have iy := ins (mem_ball.mpr ((dist_comm y x).trans_lt hxy))
    exact (diff i.val n x (ins (mem_ball_self hd)) y iy).trans
      (mul_le_mul_of_nonneg_right ((leD i).trans db) (Real.rpow_nonneg dist_nonneg _))
  · have pos : 0 < δ ^ α := Real.rpow_pos_of_pos hd _
    have lo := Real.rpow_le_rpow hd.le (le_of_not_gt hxy) ha.le
    calc
      dist (f n x) (f n y) ≤ 2 * D := by
        rw [dist_eq_norm,two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (bd n x hx) (bd n y hy))
      _ = (2 * D / δ ^ α) * δ ^ α := (div_mul_cancel₀ _ pos.ne').symm
      _ ≤ B * dist x y ^ α := mul_le_mul (le_max_right _ _) lo pos.le bn

/-- Restriction to each parameter slice preserves the Hölder constant. -/
theorem compact_family_cube_bounds {V : Type*} [PseudoMetricSpace V]
    {K : Set (V × E)} (hK : IsCompact K) {f : ℕ → V × E → ℝ} {α : ℝ}
    (hf : ∀ z ∈ K, UniformHolderNear α f z) (ha : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n p h, (∀ x ∈ closedBall (0:E) h, (p,x) ∈ K) →
      CubeBound (fun x => f n (p,x)) h α B := by
  obtain ⟨B,hB,b,d⟩ := compact_family_bounds hK hf ha
  refine ⟨B,hB,?_⟩
  intro n p h inc
  refine ⟨fun x hx => ?_,?_⟩
  · simpa only [Real.norm_eq_abs] using b n (p,x) (inc x hx)
  · intro x hx y hy
    have hd := d n (p,x) (inc x hx) (p,y) (inc y hy)
    rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at hd
    exact hd

end Ricci5.Kummer.Concentration
