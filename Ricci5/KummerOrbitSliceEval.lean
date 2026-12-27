import Ricci5.KummerOrbitDiskOmega

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instSliceEvalTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem jet_translate (l : List C2) {F : C2 → Two} (sm : ContDiff ℝ ∞ F) (x : C2) :
    jetList l (fun y => F (x+y)) = fun y => jetList l F (x+y) := by
  induction l generalizing F with
  | nil => rfl
  | cons v l ih =>
    have eq : along v (fun y => F (x+y)) = fun y => along v F (x+y) := by
      funext y
      have g : HasFDerivAt (fun z => x+z) (ContinuousLinearMap.id ℝ C2) y :=
        (hasFDerivAt_id (𝕜:=ℝ) y).const_add x
      exact DFunLike.congr_fun (((sm.differentiable (by simp) (x+y)).hasFDerivAt.comp y g).fderiv) v
    rw [jetList,eq]
    exact ih (F:=along v F) (contDiff_iff_contDiffAt.mpr fun y => jet_smooth [v] (sm.contDiffAt (x:=y)))



variable {r R : ℝ} {S : Set Labels}

theorem disk_lone (X : DiskLp r Two) :
    (∫ x, ‖X x‖ ∂diskMeasure r) ≤ ((diskMeasure r).real univ + 1) * ‖X‖ := by
  have : IsFiniteMeasure (diskMeasure r) :=
    ⟨by rw [diskMeasure,Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  by_cases h : X = 0
  · subst X
    rw [norm_zero,mul_zero]
    apply le_of_eq
    exact integral_eq_zero_of_ae (by
      filter_upwards [Lp.coeFn_zero Two 2 (diskMeasure r)] with x hx
      rw [hx,Pi.zero_apply,norm_zero]; rfl)
  have k := (Lp.memLp X).integrable_norm_pow (p:=2) (by norm_num)
  have j := ((Lp.memLp X).integrable (by norm_num)).norm.const_mul ‖X‖
  have c := integrable_const (μ:=diskMeasure r) (‖X‖^2)
  have t := integral_mono j (c.add k) (by
    intro x
    change ‖X‖ * ‖X x‖ ≤ ‖X‖^2 + ‖X x‖^2
    nlinarith only [sq_nonneg (‖X‖ - ‖X x‖),sq_nonneg ‖X‖,sq_nonneg ‖X x‖])
  rw [integral_add' c k,integral_const,smul_eq_mul,integral_const_mul,←window_ltwo_norm] at t
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  exact t.trans_eq (by ring)

theorem disk_eval_bound :
    ∃ (l : List C2) (D : ℝ), l.length = 4 ∧ 0 < D ∧
    ∀ {R : ℝ} {F : C2 → Two}, ContDiff ℝ ∞ F → tsupport F ⊆ closedBall (0:C2) R →
    ∀ X : DiskLp R Two, (∀ᵐ x ∂diskMeasure R, X x = jetList l F x) →
    ∀ x, ‖F x‖ ≤ D * ((diskMeasure R).real univ + 1) * ‖X‖ := by
  obtain ⟨l,D,len,dp,test⟩ := slice_four
  refine ⟨l,D,len,dp,?_⟩
  intro R F sm sup X e x
  have cp : HasCompactSupport F := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sup
  have t := test (fun y => F (x+y)) (sm.comp (contDiff_const.add contDiff_id))
    (cp.comp_homeomorph (Homeomorph.addLeft x))
  have out : ∀ y ∈ (closedBall (0:C2) R)ᶜ, ‖jetList l F y‖ = 0 := by
    intro y hy
    have g := notMem_tsupport_iff_eventuallyEq.mp (mt (@sup y) hy)
    rw [(jet_germ l g).self_of_nhds,jet_zero,Pi.zero_apply,norm_zero]
  have eq : (∫ y, ‖jetList l F y‖ ∂windowHaar) = ∫ y, ‖X y‖ ∂diskMeasure R := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero out]
    exact integral_congr_ae (e.mono fun _ h => congrArg norm h.symm)
  rw [add_zero,←jet_two,jet_translate l sm,
    integral_add_left_eq_self (fun y => ‖jetList l F y‖) x,eq] at t
  rw [mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_left (disk_lone X) dp.le)


abbrev DiskContinuous (r : ℝ) := C(↥(closedBall (0:C2) r),Two)

def sliceGraph (r R : ℝ) (l : List C2) :
    Submodule ℝ (DiskLp R Two × DiskContinuous r) where
  carrier := {p | ∃ F : C2 → Two, ContDiff ℝ ∞ F ∧ tsupport F ⊆ closedBall (0:C2) R ∧
    (∀ᵐ x ∂diskMeasure R, p.1 x = jetList l F x) ∧
    ∀ x : ↥(closedBall (0:C2) r), p.2 x = F x}
  zero_mem' := by
    refine ⟨0,contDiff_const,by simp,?_,fun _ => rfl⟩
    rw [jet_zero]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro X Y ⟨F,c,h,k,i⟩ ⟨G,d,g,m,j⟩
    refine ⟨F+G,c.add d,(tsupport_add F G).trans (union_subset h g),?_,?_⟩
    · filter_upwards [k,m,Lp.coeFn_add X.1 Y.1] with x hx hy he
      exact he.trans ((congrArg₂ (· + ·) hx hy).trans
        (jet_add l (c.contDiffAt (x:=x)) d.contDiffAt).symm)
    · intro x
      exact congrArg₂ (· + ·) (i x) (j x)
  smul_mem' := by
    rintro a X ⟨F,c,h,k,i⟩
    refine ⟨a • F,c.const_smul a,?_,?_,fun x => congrArg (a • ·) (i x)⟩
    · intro x hx
      by_contra e
      have m := notMem_tsupport_iff_eventuallyEq.mp (mt (@h x) e)
      apply (notMem_tsupport_iff_eventuallyEq.mpr _ hx)
      filter_upwards [m] with y hy
      simp only [Pi.smul_apply,hy,Pi.zero_apply,smul_zero]
    · filter_upwards [k,Lp.coeFn_smul a X.1] with x hx he
      exact he.trans ((congrArg (a • ·) hx).trans
        (jet_linear l (a • ContinuousLinearMap.id ℝ Two) (c.contDiffAt (x:=x))).symm)

theorem slice_graph_smooth (op : IsOpen S)
    {F : Labels → C2 → Two} (sm : ∀ u ∈ S, ContDiff ℝ ∞ (F u))
    (supp : ∀ u ∈ S, tsupport (F u) ⊆ closedBall (0:C2) R)
    (bd : ∀ l : List C2, l.length = 4 → DiskSmooth S R (fun u => jetList l (F u)))
    {Y : Labels → DiskContinuous r} (e : ∀ u ∈ S, ∀ x : ↥(closedBall (0:C2) r), Y u x = F u x) :
    ContDiffOn ℝ ∞ Y S := by
  let _ := two_finite
  let _ := FiniteDimensional.complete ℝ Two
  obtain ⟨l,D,len,dp,test⟩ := disk_eval_bound
  obtain ⟨X,c,k⟩ := bd l len
  refine disk_graph_smooth (X:=X) (Y:=Y) (K:=sliceGraph r R l)
    (C:=D*((diskMeasure R).real univ + 1)) op c ?_ ?_
  · intro u hu
    exact ⟨F u,sm u hu,supp u hu,k u hu,e u hu⟩
  rintro z ⟨f,h,q,p,a⟩
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [a x]
  exact test h q _ p x

end Ricci5.Kummer.Forms.IndependentMarking
