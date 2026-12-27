import Ricci5.KummerB3Hodge

/-! # Scalar and tensor rigidity on a closed connected fibre -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Metric

/-- d is a scalar differential in a moving frame. A chart pullback
differentiates by contracting with the component one-forms. -/
def ScalarRate {X : Type*} [TopologicalSpace X] (f : X → ℝ) (d : X → I → ℝ) :=
  ∀ x, ∃ (r : ℝ) (c : (I → ℝ) → X), 0 < r ∧ c 0 = x ∧ c '' ball 0 r ∈ 𝓝 x ∧
    ∀ y ∈ ball 0 r, ∃ w : I → (I → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (f ∘ c) (∑ j, d (c y) j • w j) y

omit [MeasurableSpace X] in
theorem ScalarRate.constant [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℝ}
    {d : X → I → ℝ} (h : ScalarRate f d) (z : ∀ x j, d x j = 0) (x y : X) :
    f x = f y := by
  suffices IsLocallyConstant f from this.apply_eq_of_preconnectedSpace x y
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  obtain ⟨r,c,hr,hc,mem,diff⟩ := h a
  have e (t) (ht : t ∈ ball 0 r) : HasFDerivAt (f ∘ c) (0 : (I → ℝ) →L[ℝ] ℝ) t := by
    obtain ⟨w,k⟩ := diff t ht
    simpa [z] using k
  filter_upwards [mem] with b hb
  obtain ⟨t,ht,rfl⟩ := hb
  rw [← hc]
  apply (convex_ball (0 : I → ℝ) r).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := f ∘ c) _ _ ht (mem_ball_self hr)
  · exact fun t h => (e t h).differentiableAt.differentiableWithinAt
  · exact fun t h => (e t h).hasFDerivWithinAt.fderivWithin
      (isOpen_ball.uniqueDiffOn _ h)

theorem pair_self_nonneg (V : Mat) : 0 ≤ tensorPair V V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem entry_le (V : Mat) (i j : I) : (V i j)^2 ≤ tensorPair V V := by
  rw [sq]
  apply le_trans _ (Finset.single_le_sum (f := fun k => ∑ l, V k l*V k l)
    (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun l => V i l*V i l) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ j)

theorem curvature_one {R : Curv} (r : FlatRicci R) : curvature R 1 = 0 := by
  ext i j
  simp only [curvature,Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Matrix.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (r.ric i j)
  rw [r.skew k i j k,r.sym k i j k,r.skew k j k i,r.sym k j k i,neg_neg]

theorem parallel_lap {R : Curv} (r : FlatRicci R) (q : NormalData)
    (p : ∀ i j, R i j * q.val = q.val * R i j) (h : q.operator R = 0) :
    (∑ i, q.dd i i) = 0 := by
  have g := curvature_left r.sym p 1
  rw [Matrix.mul_one,curvature_one r,Matrix.mul_zero] at g
  rwa [NormalData.operator,lap,g,smul_zero,sub_zero,neg_eq_zero] at h

def bochner (q : NormalData) : VectorJet where
  val i := tensorPair (q.d i) q.val
  d i j := tensorPair (q.dd i j) q.val + tensorPair (q.d j) (q.d i)

theorem bochner_trace (q : NormalData) (h : (∑ i, q.dd i i) = 0) :
    (bochner q).d.trace = ∑ i, tensorPair (q.d i) (q.d i) := by
  change (∑ i, (bochner q).d i i) = _
  simp only [bochner,Finset.sum_add_distrib,← tensor_sum,h]
  simp [tensorPair]

theorem bochner_rigid [TopologicalSpace X] [μ.IsOpenPosMeasure]
    {C : Calculus μ} {q : X → NormalData} (h : ∀ x, ∑ i, (q x).dd i i = 0)
    (s : C.vector (fun x => bochner (q x)))
    (a : Continuous (fun x => (bochner (q x)).d.trace))
    (b : Integrable (fun x => (bochner (q x)).d.trace) μ) :
    ∀ x i, (q x).d i = 0 := by
  have k : 0 ≤ (fun x => (bochner (q x)).d.trace) := by
    intro x
    change 0 ≤ (bochner (q x)).d.trace
    rw [bochner_trace _ (h x)]
    exact Finset.sum_nonneg fun _ _ => pair_self_nonneg _
  intro x i
  have t : (bochner (q x)).d.trace = 0 := by
    by_contra z
    exact (C.stokes _ s).not_gt (integral_pos_of_integrable_nonneg_nonzero a b k z)
  rw [bochner_trace _ (h x)] at t
  have n := Finset.single_le_sum (f := fun j => tensorPair ((q x).d j) ((q x).d j))
    (fun _ _ => pair_self_nonneg _) (Finset.mem_univ i)
  ext j l
  rw [Matrix.zero_apply]
  have c := entry_le ((q x).d i) j l
  nlinarith

end Ricci5.Kummer.Projection.Tensor
