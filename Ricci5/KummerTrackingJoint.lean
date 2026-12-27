import Ricci5.KummerMicroscopeFlatten

/-! # Uniform local Hölder control with a prescribed joint limit -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Tracking

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder Metric
variable {I : Type*} {l : Filter I} {T S α r s : ℝ} {z y : Y} {f g : I → Field}
variable {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F F' : I → Y → V} {G : I → Y → W} {v v' : V} {w : W} {u : V → W}

structure Track (l : Filter I) (T α : ℝ) (F : I → Y → V) (z : Y) (v : V) : Prop where
  limit : Tendsto (Function.uncurry F) (joint l T z) (𝓝 v)
  osc : ∃ D ∈ 𝓝[slab T] z, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n in l, ∀ x ∈ D, ∀ y ∈ D, ∀ r : ℝ, 0 < r → Near x y r →
      dist (F n y) (F n x) ≤ C*r^α

theorem scalar (a : Controlled l T α f z)
    (b : Tendsto (Function.uncurry f) (joint l T z) (𝓝 r)) : Track l T α f z r := by
  obtain ⟨D,d,C,k,e⟩ := a
  exact ⟨b,D,d,C,k,e.mono fun n h _ m _ v _ p q =>
    (Real.dist_eq _ _).trans_le (h.2 m v p q)⟩

theorem Track.control (a : Track l T α f z r) : Controlled l T α f z := by
  obtain ⟨D,d,C,k,e⟩ := a.osc
  obtain ⟨U,h,B,m,g⟩ := Filter.mem_prod_iff.mp
    (a.limit.abs.eventually (ge_mem_nhds (lt_add_one _)))
  refine ⟨D ∩ B,inter_mem d m,max C (|r|+1),le_max_of_le_left k,?_⟩
  filter_upwards [e,h] with n p q
  refine ⟨fun x v => le_max_of_le_right (@g (n,x) ⟨q,v.2⟩),?_⟩
  intro x u y v t i j
  rw [←Real.dist_eq]
  exact (p x u.1 y v.1 _ i j).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg i.le _))

omit [NormedSpace ℝ V] in
theorem const {a : I → V} (e : Tendsto a l (𝓝 v)) (T α : ℝ) (z : Y) :
    Track l T α (fun n _ => a n) z v :=
  ⟨e.comp joint_fst,univ,univ_mem,0,le_rfl,Eventually.of_forall fun _ _ _ _ _ _ _ _ =>
    by rw [dist_self,zero_mul]⟩

theorem fade (a : Fades l T f z) :
    Tendsto (Function.uncurry f) (joint l T z) (𝓝 0) := by
  obtain ⟨D,d,e⟩ := a
  apply Metric.tendsto_nhds.mpr
  intro ε h
  filter_upwards [joint_snd.eventually d,joint_fst.eventually (e _ (half_pos h))] with v q m
  rw [Real.dist_eq,sub_zero]
  exact (m v.2 q).trans_lt (half_lt_self h)

end Ricci5.Tracking
