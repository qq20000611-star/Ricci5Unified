import Ricci5.KummerOrbitCoupledStep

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

variable {o : C2} {r ρ : ℝ} {P : C2 → CoupledRows} {U : C2 → ChartTriple}

theorem local_chart_order {n : ℕ} {f : C2 → ℝ}
    (sm : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ n f x) (hr : r ∈ Ioo (0:ℝ) ρ) :
    ∃ g, ChartOrder n g ∧ HasCompactSupport g ∧ EqOn g f (closedBall o r) := by
  let χ : ContDiffBump o := ⟨r,ρ,hr.1,hr.2⟩
  have sc : tsupport (χ : C2 → ℝ) ⊆ closedBall o ρ := χ.tsupport_eq.subset
  have cc : HasCompactSupport (χ : C2 → ℝ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sc
  let a := (χ : C2 → ℝ) * f
  have ca : ContDiff ℝ n a := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ closedBall o ρ
    · exact χ.contDiff.contDiffAt.mul (sm x hx)
    · have inc : tsupport a ⊆ closedBall o ρ := tsupport_mul_subset_left.trans sc
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@inc x) hx))
  refine ⟨_,(chartOrder_smooth χ.contDiff cc n).mul_finite cc ca cc.mul_right,cc.mul_left,?_⟩
  intro x hx
  simp only [a,Pi.mul_apply,χ.one_of_mem_closedBall hx,one_mul,mul_one]

theorem CoupledPatch.order (a : CoupledPatch (closedBall o ρ) P U) :
    TripleOrder 3 o ρ U := by
  intro r hr L
  obtain ⟨s,rs,sρ⟩ := exists_between hr.2
  have sub : closedBall o s ⊆ closedBall o ρ := closedBall_subset_closedBall sρ.le
  have weak (j) : WeakPatch (closedBall o s) (fun x => U x j) := by
    refine ⟨(a.weak j).1.mono_measure (Measure.restrict_mono sub le_rfl),?_⟩
    intro φ hφ inc a₁ b₁ c₁
    have z := (a.weak j).2 φ hφ (inc.trans sub) a₁ b₁ c₁
    simp only [testRate_global (inc.trans sub)] at z
    simpa only [testRate_global inc] using z
  have src : TripleSource 3 (closedBall o s) P U := by
    intro j
    apply local_chart_order (ρ:=ρ) _ ⟨hr.1.trans rs,sρ⟩
    intro x hx
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (a.source x hx) j.1) j.2
  exact triple_order 2 weak (fun x hx => (a.regular x (sub hx)).of_le (by norm_num))
    (fun x hx => a.negative x (sub hx)) (fun x hx => a.regular x (sub hx)) src r ⟨hr.1,rs⟩ L

theorem TripleOrder.add {V : C2 → ChartTriple} {n : ℕ}
    (a : TripleOrder n o ρ U) (b : TripleOrder n o ρ V) : TripleOrder n o ρ (U+V) := by
  intro r hr L
  obtain ⟨f,hf,cf,ef⟩ := a r hr L
  obtain ⟨g,hg,cg,eg⟩ := b r hr L
  refine ⟨_,hf.add hg,cf.add cg,?_⟩
  intro x hx
  simp only [Pi.add_apply,map_add,ef hx,eg hx]


theorem spatial_closed_derivative {B : C2 → Two} (sm : ∀ x ∈ modeBall, ContDiffAt ℝ 3 B x)
    (cl : ∀ x ∈ modeBall, extDeriv B x = 0) (v : C2) {x : C2} (hx : x ∈ modeBall) :
    Mode.ClosedTwoAt (fun y => fderiv ℝ B y v) x := by
  refine ⟨((sm x hx).fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const,?_⟩
  let a := fun z => insertDir v (B z)
  have e : dOne a =ᶠ[𝓝 x] (fun y => fderiv ℝ B y v) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact cartan2 ((sm y hy).differentiableAt (by norm_num)) (cl y hy) v
  have ca : ContDiffAt ℝ 3 a x := (insertDir v).contDiff.contDiffAt.comp x (sm x hx)
  rw [←e.extDeriv_eq]
  exact extDeriv_extDeriv_apply (asOne_smoothAt ca) (by norm_num)

theorem spatial_weak_patch {X : Labels × C2 → ChartTriple} {u : Labels}
    (sm : ∀ x ∈ modeBall, ContDiffAt ℝ 3 (fun y => X (u,y)) x)
    (df : ∀ x ∈ modeBall, DifferentiableAt ℝ X (u,x))
    (cl : ∀ x ∈ modeBall, ∀ j, extDeriv (fun y => X (u,y) j) x = 0)
    {S : Set C2} (hk : IsCompact S) (sub : S ⊆ modeBall) (v : C2) (j : Fin 3) :
    WeakPatch S (fun x => fderiv ℝ X (u,x) (0,v) j) := by
  let B := fun y => X (u,y) j
  have cb (x) (hx : x ∈ modeBall) : ContDiffAt ℝ 3 B x := contDiffAt_pi.mp (sm x hx) j
  have eq (x) (hx : x ∈ modeBall) : fderiv ℝ B x v = fderiv ℝ X (u,x) (0,v) j := by
    let L : ChartTriple →L[ℝ] Two := ContinuousLinearMap.proj j
    have g : HasFDerivAt (fun y => (u,y)) (ContinuousLinearMap.inr ℝ Labels C2) x :=
      (hasFDerivAt_const u x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
    have h := L.hasFDerivAt.comp x ((df x hx).hasFDerivAt.comp x g)
    exact DFunLike.congr_fun h.fderiv v
  have c (x) (hx : x ∈ S) : Mode.ClosedTwoAt (fun y => fderiv ℝ X (u,y) (0,v) j) x := by
    have e : (fun y => fderiv ℝ X (u,y) (0,v) j) =ᶠ[𝓝 x] (fun y => fderiv ℝ B y v) := by
      filter_upwards [isOpen_ball.mem_nhds (sub hx)] with y hy using (eq y hy).symm
    have t := spatial_closed_derivative cb (fun y hy => cl y hy j) v (sub hx)
    exact ⟨t.1.congr_of_eventuallyEq e,e.extDeriv_eq.trans t.2⟩
  have ct : ContinuousOn (fun x => fderiv ℝ X (u,x) (0,v) j) S :=
    fun x hx => (c x hx).1.continuousAt.continuousWithinAt
  refine ⟨?_,distribution_closed_of_classical hk c⟩
  apply (memLp_two_iff_integrable_sq_norm (ct.aestronglyMeasurable hk.measurableSet)).mpr
  exact (ct.norm.pow 2).integrableOn_compact hk

end Ricci5.Kummer.Forms.IndependentMarking
