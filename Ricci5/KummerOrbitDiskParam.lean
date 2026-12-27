import Ricci5.KummerOrbitDiskUniform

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
local instance instDiskParamTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {r : ℝ} {S : Set Labels} {B : Labels → C2 → Two}

def diskParam (p : Labels) (B : Labels → C2 → Two) (u : Labels) (x : C2) :=
  fderiv ℝ (fun v => B v x) u p

theorem DiskUniform.slice (h : DiskUniform S r B) {x : C2} (hx : x ∈ ball 0 r) :
    ContDiffOn ℝ ∞ (fun u => B u x) S := by
  obtain ⟨Y,c,e⟩ := h
  let w : ↥(closedBall (0:C2) r) := ⟨x,ball_subset_closedBall hx⟩
  let L : DiskContinuous r →L[ℝ] Two := ContinuousMap.evalCLM ℝ w
  have cl : ContDiffOn ℝ ∞ (L ∘ Y) S := L.contDiff.comp_contDiffOn c
  exact cl.congr (fun u hu => (e u hu w hx).symm)

theorem DiskUniform.continuous (h : DiskUniform S r B) :
    ContinuousOn (fun z : Labels × C2 => B z.1 z.2) (S ×ˢ ball 0 r) := by
  obtain ⟨Y,c,e⟩ := h
  intro z hz
  let w : ↥(closedBall (0:C2) r) := ⟨z.2,ball_subset_closedBall hz.2⟩
  rw [ContinuousWithinAt,←e _ hz.1 w hz.2]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have a : ContinuousWithinAt (fun t : Labels × C2 => Y t.1) (S ×ˢ ball 0 r) z :=
    (c.continuousOn _ hz.1).comp continuousWithinAt_fst (fun _ hu => hu.1)
  obtain ⟨δ,dp,k⟩ := Metric.continuousAt_iff.mp ((Y z.1).continuous.continuousAt (x:=w)) _ (half_pos ep)
  filter_upwards [a.tendsto (ball_mem_nhds (Y z.1) (half_pos ep)),self_mem_nhdsWithin,
    (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (ball_mem_nhds z.2 dp)] with t ht mt dx
  let y : ↥(closedBall (0:C2) r) := ⟨t.2,ball_subset_closedBall mt.2⟩
  rw [←e _ mt.1 y mt.2]
  have b := (ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist (Y t.1) (Y z.1))) y
  exact (dist_triangle _ (Y z.1 y) _).trans_lt
    ((add_lt_add (b.trans_lt ht) (k (x:=y) dx)).trans_eq (add_halves ε))

theorem DiskUniform.param (h : DiskUniform S r B) (op : IsOpen S) (p : Labels) :
    DiskUniform S r (diskParam p B) := by
  obtain ⟨Y,c,e⟩ := h
  have dg := c.fderiv_of_isOpen (m:=∞) op (by simp)
  refine ⟨fun u => fderiv ℝ Y u p,dg.clm_apply contDiffOn_const,?_⟩
  intro u hu x hx
  let L : DiskContinuous r →L[ℝ] Two := ContinuousMap.evalCLM ℝ x
  have eq : (fun v => B v x) =ᶠ[𝓝 u] L ∘ Y := by
    filter_upwards [op.mem_nhds hu] with v hv using (e v hv x hx).symm
  have d := (c.contDiffAt (op.mem_nhds hu)).differentiableAt (by simp)
  unfold diskParam
  rw [eq.fderiv_eq,(L.hasFDerivAt.comp u d.hasFDerivAt).fderiv]
  rfl



def diskSlope (B : Labels → C2 → Two) (u p : Labels) (t : ℝ) (x : C2) :=
  t⁻¹ • (B (u+t • p) x - B u x)

theorem DiskUniform.slope (h : DiskUniform S r B) (op : IsOpen S)
    {u : Labels} (hu : u ∈ S) (p : Labels) :
    TendstoUniformlyOn (diskSlope B u p) (diskParam p B u) stepFilter (ball 0 r) := by
  obtain ⟨Y,c,e⟩ := h
  have d := (c.contDiffAt (op.mem_nhds hu)).differentiableAt (by simp)
  have t : Tendsto (fun t : ℝ => t⁻¹ • (Y (u+t • p)-Y u)) stepFilter
      (𝓝 (fderiv ℝ Y u p)) :=
    hasLineDerivAt_iff_tendsto_slope_zero.mp (d.hasFDerivAt.hasLineDerivAt p)
  have m : Tendsto (fun t : ℝ => u+t • p) stepFilter (𝓝 u) := by
    simpa using (tendsto_const_nhds (x:=u)).add
      ((tendsto_id (x:=stepFilter)).mono_right nhdsWithin_le_nhds |>.smul_const p)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  filter_upwards [t (ball_mem_nhds (fderiv ℝ Y u p) ep),m (op.mem_nhds hu)] with a ha ma
  intro x hx
  let w : ↥(closedBall (0:C2) r) := ⟨x,ball_subset_closedBall hx⟩
  let L : DiskContinuous r →L[ℝ] Two := ContinuousMap.evalCLM ℝ w
  have eq : (fun v => B v x) =ᶠ[𝓝 u] L ∘ Y := by
    filter_upwards [op.mem_nhds hu] with v hv using (e v hv w hx).symm
  have b := (ContinuousMap.dist_le dist_nonneg).mp
    (le_refl (dist (a⁻¹ • (Y (u+a • p)-Y u)) (fderiv ℝ Y u p))) w
  rw [ContinuousMap.smul_apply,ContinuousMap.sub_apply,e _ ma _ hx,e _ hu _ hx] at b
  unfold diskParam
  rw [eq.fderiv_eq,(L.hasFDerivAt.comp u d.hasFDerivAt).fderiv,dist_comm]
  exact b.trans_lt ha

theorem disk_tendsto_clm {ι : Type} {l : Filter ι} {f : ι → C2 →L[ℝ] Two}
    {g : C2 →L[ℝ] Two} (h : ∀ y, Tendsto (fun i => f i y) l (𝓝 (g y))) :
    Tendsto f l (𝓝 g) := by
  let e : (C2 →L[ℝ] Two) ≃L[ℝ] (Fin (Module.finrank ℝ C2) → Two) :=
    ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).arrowCongr
      (1 : Two ≃L[ℝ] Two)).trans (ContinuousLinearEquiv.piRing _)
  rw [e.toHomeomorph.isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds.mpr fun i => h _


theorem DiskUniform.exchange (h : DiskUniform S r B) (op : IsOpen S)
    (sp : ∀ u ∈ S, DifferentiableOn ℝ (B u) (ball 0 r))
    (dv : ∀ v, DiskUniform S r (fun u => along v (B u)))
    {u : Labels} (hu : u ∈ S) (p : Labels) {x : C2} (hx : x ∈ ball 0 r) :
    DifferentiableAt ℝ (diskParam p B u) x ∧
    ∀ v, along v (diskParam p B u) x = diskParam p (fun a => along v (B a)) u x := by
  let A := fun (y : C2) (w : Labels) => fderiv ℝ (B w) y
  let D := fun y => fderiv ℝ (A y) u p
  let T := fun (t : ℝ) (y : C2) => t⁻¹ • (A y (u+t • p) - A y u)
  have de (y : C2) (hy : y ∈ ball 0 r) (v : C2) :
      D y v = diskParam p (fun a => along v (B a)) u y := by
    have c : ContDiffOn ℝ ∞ (A y) S := contDiffOn_clm_apply.mpr fun w => (dv w).slice hy
    have d := (c.contDiffAt (op.mem_nhds hu)).differentiableAt (by simp)
    let L := ContinuousLinearMap.apply ℝ Two v
    exact (DFunLike.congr_fun ((L.hasFDerivAt.comp u d.hasFDerivAt).fderiv) p).symm
  have q : TendstoUniformlyOnFilter T D stepFilter (𝓝 x) := by
    let l := stepFilter ×ˢ 𝓝 x
    have a : Tendsto Prod.fst l stepFilter := tendsto_fst
    have m : Tendsto Prod.snd l (𝓝 x) := tendsto_snd
    have conv : Tendsto (fun z : ℝ × C2 => D z.2 - T z.1 z.2) l (𝓝 0) := by
      apply disk_tendsto_clm
      intro v
      apply Metric.tendsto_nhds.mpr
      intro ε ep
      have e := Metric.tendstoUniformlyOn_iff.mp ((dv v).slope op hu p) ε ep
      filter_upwards [a.eventually e,m (isOpen_ball.mem_nhds hx)] with z hz my
      rw [_root_.sub_apply,_root_.zero_apply,dist_zero_right,←dist_eq_norm,de _ my]
      exact hz _ my
    refine (Metric.tendstoUniformlyOnFilter_iff (F := T) (f := D)).mpr ?_
    intro ε ep
    filter_upwards [conv (ball_mem_nhds (0 : C2 →L[ℝ] Two) ep)] with z hz
    rw [dist_eq_norm (D z.2) (T z.1 z.2)]
    exact (mem_ball_zero_iff (a := D z.2 - T z.1 z.2)).mp hz
  have d : HasFDerivAt (diskParam p B u) (D x) x := by
    apply hasFDerivAt_of_tendstoUniformlyOnFilter (f:=diskSlope B u p) q
    · have m : Tendsto (fun t : ℝ => u+t • p) stepFilter (𝓝 u) := by
        simpa using (tendsto_const_nhds (x:=u)).add
          ((tendsto_id (x:=stepFilter)).mono_right nhdsWithin_le_nhds |>.smul_const p)
      filter_upwards [prod_mem_prod (m (op.mem_nhds hu)) (isOpen_ball.mem_nhds hx)] with z hz
      have df (w) (hw : w ∈ S) := ((sp w hw).differentiableAt
        (isOpen_ball.mem_nhds hz.2)).hasFDerivAt
      exact ((df _ hz.1).sub (df u hu)).const_smul z.1⁻¹
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (h.slope op hu p).tendsto_at hy
  exact ⟨d.differentiableAt,fun v => by rw [along,d.fderiv,de x hx]⟩

end Ricci5.Kummer.Forms.IndependentMarking
