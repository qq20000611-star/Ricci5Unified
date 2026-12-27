import Ricci5.KummerOrbitRoughStep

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

theorem TripleOrder.advance {n : ℕ} {o : C2} {ρ : ℝ} {U : C2 → ChartTriple}
    (sm : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ 3 U x)
    (h : TripleOrder n o ρ U)
    (gain : ∀ v : C2, TripleOrder n o ρ (fun x => fderiv ℝ U x v)) :
    TripleOrder (n+1) o ρ U := by
  intro r hr L
  obtain ⟨s,rs,sρ⟩ := exists_between hr.2
  obtain ⟨t,st,tρ⟩ := exists_between sρ
  let χ : ContDiffBump o := ⟨r,s,hr.1,rs⟩
  have sc : tsupport (χ : C2 → ℝ) ⊆ closedBall o s := χ.tsupport_eq.subset
  have cc : HasCompactSupport (χ : C2 → ℝ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sc
  let f := L ∘ U
  let ζ : ContDiffBump o := ⟨t,(t+ρ)/2,hr.1.trans (rs.trans st),by linarith⟩
  have cz : HasCompactSupport (ζ : C2 → ℝ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ζ.tsupport_eq.subset
  let g := (ζ : C2 → ℝ) * f
  have ca : ContDiff ℝ 3 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ closedBall o ρ
    · exact ζ.contDiff.contDiffAt.mul (L.contDiff.contDiffAt.comp x (sm x hx))
    · have inc : tsupport g ⊆ closedBall o ρ := tsupport_mul_subset_left.trans (ζ.tsupport_eq.subset.trans (closedBall_subset_closedBall (by change (t+ρ)/2 ≤ ρ; linarith)))
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@inc x) hx))
  have hg : ChartOrder n g := by
    obtain ⟨q,hq,_,eq⟩ := h ((t+ρ)/2) ⟨by linarith [hr.1],by linarith⟩ L
    apply (hq.mul_smooth ζ.contDiff cz).congr_ae
    filter_upwards with x
    simp only [g,Pi.mul_apply]
    by_cases hx : x ∈ closedBall o ((t+ρ)/2)
    · rw [eq hx];rfl
    · have z : x ∉ tsupport (ζ : C2 → ℝ) := by rw [ζ.tsupport_eq];exact hx
      rw [image_eq_zero_of_notMem_tsupport z,zero_mul,zero_mul]
  have cg : ContDiff ℝ 1 g := ca.of_le (by norm_num)
  have eq (x) (hx : x ∈ closedBall o s) : g =ᶠ[𝓝 x] f := by
    filter_upwards [ζ.eventuallyEq_one_of_mem_ball (closedBall_subset_ball st hx)] with y hy
    simp [g,show ζ y = 1 from hy]
  refine ⟨(χ : C2 → ℝ)*g,cutoff_order_step hg χ.contDiff cc ?_,cc.mul_right,?_⟩
  · intro i
    obtain ⟨h,hh,_,e⟩ := gain (tangentBasis i) s ⟨hr.1.trans rs,sρ⟩ L
    refine ⟨_,h,chart_weak_cOne cg cz.mul_right _,hh,?_⟩
    intro x hx
    have d := (sm x (closedBall_subset_closedBall sρ.le (sc hx))).differentiableAt (by norm_num)
    rw [e (sc hx),jetKernelDir,(eq x (sc hx)).fderiv_eq]
    exact (DFunLike.congr_fun (L.hasFDerivAt.comp x d.hasFDerivAt).fderiv _).symm
  · intro x hx
    rw [Pi.mul_apply,χ.one_of_mem_closedBall hx,one_mul]
    exact (eq x (closedBall_subset_closedBall rs.le hx)).self_of_nhds

end Ricci5.Kummer.Forms.IndependentMarking
