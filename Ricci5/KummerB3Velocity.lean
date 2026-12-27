import Ricci5.KummerB3Strip

/-! # Uniform bounds on the entire period matrix and its axial derivative -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

variable {Ω : Type*} {a : Central Ω X} {i : ι} {β : κ → ℝ}
  {p : Axial → Matrix ι κ ℝ} {z : Ω → Axial} {c d : Ω → ℝ}
  {u : Ω → X → Point} {Z : Ω → X → Test}

namespace Strip
variable (b : Strip a H p z i β c d u Z)

include b in
theorem coefficient : Big a.z 1 c := by
  obtain ⟨V,hV,vol⟩ := b.volume
  obtain ⟨K,k⟩ := b.data.background.c.big
  have hit (n : Ω) : Nonempty X := by
    by_contra! e
    have hv := hV.trans_le (vol n)
    have z : (Set.univ : Set X) = ∅ := Set.eq_empty_of_forall_notMem (fun x _ => isEmptyElim x)
    simp [z] at hv
  have f (n) (x : X) := (b.atPoint n).coeff x
  refine ⟨K,k.pos,?_,?_,?_⟩
  · intro n
    obtain ⟨x⟩ := hit n
    simpa only [f,Pi.one_apply] using k.value (n,x)
  · intro n m l
    obtain ⟨x⟩ := hit n
    simpa only [f,Pi.one_apply] using k.other (n,x) (m,x) ⟨l,rfl⟩
  intro n m l
  obtain ⟨x⟩ := hit n
  simpa only [f] using! k.osc (n,x) (m,x) ⟨l,rfl⟩

include b in
theorem graph_bound (n : Ω) (l : ι) (j : κ) : |p (z n) l j| ≤ 1 := by
  let t := b.atPoint n
  have k := t.dz.frame.plus.pair t.dz.frame.plus l l
  rw [one_apply_eq_self,real_inner_self_eq_norm_sq,ite_eq_left_iff.mpr (by simp)] at k
  have e := Finset.single_le_sum (s := Finset.univ)
    (f := fun r => t.m.p l r*t.m.p l r) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [t.alongZ.graph]
  nlinarith only [sq_abs (t.m.p l j),sq_nonneg ‖t.m.A l‖,e,k,abs_nonneg (t.m.p l j)]

variable [CompactSpace X] [OpensMeasurableSpace X] [PreconnectedSpace X]

include b in
theorem velocity_bound :
    ∃ K ≥ 1, ∀ n l j, |velocity p (z n) l j| ≤ K*a.rate n := by
  obtain ⟨K,k,r⟩ := b.kinetic
  refine ⟨1+Real.sqrt K,le_add_of_nonneg_right (Real.sqrt_nonneg _),?_⟩
  intro n l j
  let t := b.atPoint n
  have hr := a.rate_nn n
  have en : ‖t.dz.C 0 (t.m.A l)‖ ≤ Real.sqrt K*a.rate n := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow,Real.sq_sqrt k]
    exact r n l
  have bn : ‖t.m.B j‖ ≤ 1 := by nlinarith [t.dz.frame.minus.bound j]
  rw [t.alongZ.rate,← t.m.read t.dz.acts t.dz.symmetric,probe,of_apply,abs_mul]
  have s := (abs_real_inner_le_norm (t.dz.C 0 (t.m.A l)) (t.m.B j)).trans
    (mul_le_mul en bn (norm_nonneg _) (by positivity))
  apply (mul_le_mul_of_nonneg_left s (abs_nonneg _)).trans
  norm_num
  nlinarith only [hr,mul_nonneg (Real.sqrt_nonneg K) hr]

end Strip

theorem diagonal_bound {w f : Ω → ℝ} {K : ℝ} (h : 1 ≤ K)
    (k : ∀ i, |f i| ≤ K*w i) : Big (Zone.diagonal Ω) w f := by
  refine ⟨K,h,k,?_,?_⟩
  · rintro i _ (rfl : i = _); exact k i
  rintro i _ (rfl : i = _)
  simp [Zone.diagonal]

namespace Strip
variable (b : Strip a H p z i β c d u Z)

include b in
theorem graph_diag (e : a.z = .diagonal Ω) : MatBig a.z 1 (fun n => p (z n)) := by
  rw [e]
  exact fun l j => diagonal_bound (le_refl 1) fun n => by simpa using b.graph_bound n l j

variable [CompactSpace X] [OpensMeasurableSpace X] [PreconnectedSpace X]

include b in
theorem velocity_diag (e : a.z = .diagonal Ω) :
    MatBig a.z a.rate (fun n => velocity p (z n)) := by
  rw [e]
  obtain ⟨K,k,r⟩ := b.velocity_bound
  exact fun l j => diagonal_bound k fun n => r n l j

end Strip
end Ricci5.Kummer.Projection.Tensor
