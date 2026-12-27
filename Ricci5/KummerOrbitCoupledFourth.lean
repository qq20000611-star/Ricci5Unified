import Ricci5.KummerOrbitCoupledOrder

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


set_option synthInstance.maxHeartbeats 160000
local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem chart_weak_cOne {f : C2 → ℝ} (sm : ContDiff ℝ 1 f) (cp : HasCompactSupport f) (v : C2) :
    ChartWeakDerivative f v (jetKernelDir f v) := by
  have dc : Continuous (jetKernelDir f v) :=
    (sm.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have md : MemLp (jetKernelDir f v) 2 windowHaar :=
    dc.memLp_of_hasCompactSupport (cp.fderiv_apply ℝ v)
  refine ⟨md,?_⟩
  intro φ hp hc
  have mp : MemLp φ 2 windowHaar := hp.continuous.memLp_of_hasCompactSupport hc
  have mf : MemLp f 2 windowHaar := sm.continuous.memLp_of_hasCompactSupport cp
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (md.integrable_mul mp) (mf.integrable_mul (chartDir_L2 hp hc _))
    (mf.integrable_mul mp) (fun x _ => sm.differentiable one_ne_zero x)
    (fun x _ => hp.differentiable (by simp) x)

theorem triple_fourth {o : C2} {ρ : ℝ} {U : C2 → ChartTriple}
    (sm : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ 3 U x)
    (gain : ∀ v : C2, TripleOrder 3 o ρ (fun x => fderiv ℝ U x v)) :
    TripleOrder 4 o ρ U := by
  intro r hr L
  obtain ⟨s,rs,sρ⟩ := exists_between hr.2
  obtain ⟨t,st,tρ⟩ := exists_between sρ
  let χ : ContDiffBump o := ⟨r,s,hr.1,rs⟩
  let η : ContDiffBump o := ⟨t,ρ,hr.1.trans (rs.trans st),tρ⟩
  have sc : tsupport (χ : C2 → ℝ) ⊆ closedBall o s := χ.tsupport_eq.subset
  have se : tsupport (η : C2 → ℝ) ⊆ closedBall o ρ := η.tsupport_eq.subset
  have cc : HasCompactSupport (χ : C2 → ℝ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sc
  have ce : HasCompactSupport (η : C2 → ℝ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) se
  let f := L ∘ U
  let g := ((η : C2 → ℝ) * f) * (η : C2 → ℝ)
  have ca : ContDiff ℝ 3 ((η : C2 → ℝ) * f) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ closedBall o ρ
    · exact η.contDiff.contDiffAt.mul (L.contDiff.contDiffAt.comp x (sm x hx))
    · have inc : tsupport ((η : C2 → ℝ) * f) ⊆ closedBall o ρ := tsupport_mul_subset_left.trans se
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@inc x) hx))
  have hg : ChartOrder 3 g := (chartOrder_smooth η.contDiff ce 3).mul_finite ce ca ce.mul_right
  have cg : ContDiff ℝ 1 g := (ca.of_le (by norm_num)).mul η.contDiff
  have eq (x) (hx : x ∈ closedBall o s) : g =ᶠ[𝓝 x] f := by
    filter_upwards [η.eventuallyEq_one_of_mem_ball (closedBall_subset_ball st hx)] with y hy
    simp [g,show η y = 1 from hy]
  refine ⟨(χ : C2 → ℝ)*g,cutoff_order_step hg χ.contDiff cc ?_,cc.mul_right,?_⟩
  · intro i
    obtain ⟨h,hh,_,e⟩ := gain (tangentBasis i) s ⟨hr.1.trans rs,sρ⟩ L
    refine ⟨_,h,chart_weak_cOne cg ce.mul_left _,hh,?_⟩
    intro x hx
    have d := (sm x (closedBall_subset_closedBall sρ.le (sc hx))).differentiableAt (by norm_num)
    rw [e (sc hx),jetKernelDir,(eq x (sc hx)).fderiv_eq]
    exact (DFunLike.congr_fun (L.hasFDerivAt.comp x d.hasFDerivAt).fderiv _).symm
  · intro x hx
    rw [Pi.mul_apply,χ.one_of_mem_closedBall hx,one_mul]
    exact (eq x (closedBall_subset_closedBall rs.le hx)).self_of_nhds

end Ricci5.Kummer.Forms.IndependentMarking
