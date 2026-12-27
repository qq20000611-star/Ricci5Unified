import Ricci5.KummerOrbitHolderFamily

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


theorem distribution_closed_parameter {F : Labels × C2 → ChartTriple}
    {U : Set Labels} {u : Labels} (hu : U ∈ 𝓝 u) {S : Set C2} (hk : IsCompact S)
    (h : ∀ z ∈ U ×ˢ S, ContDiffAt ℝ 1 F z)
    (j : Fin 3) (cl : ∀ v ∈ U, ∀ x ∈ S, Mode.ClosedTwoAt (fun y => F (v,y) j) x)
    (p : Labels) :
    DistributionClosed S (fun x => fderiv ℝ F (u,x) (p,0) j) := by
  obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let B := closedBall u r
  have m : u ∈ B := mem_closedBall_self rp.le
  have ct : ContinuousOn (fun z => ‖fderiv ℝ F z‖) (B ×ˢ S) :=
    fun z hz => ((h z ⟨sub hz.1,hz.2⟩).fderiv_right (m:=0) (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨L,bd⟩ := ((isCompact_closedBall u r).prod hk).bddAbove_image ct
  have c : Continuous (fun t : ℝ => u + t • p) := by fun_prop
  obtain ⟨δ,dp,stay⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show (fun t : ℝ => u + t • p) ⁻¹' B ∈ 𝓝 0 from c.continuousAt.preimage_mem_nhds
      (by simpa [B] using closedBall_mem_nhds u rp))
  obtain ⟨s,_,sp,st⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let t := fun n => min (s n) δ
  have tp (n) : 0 < t n := lt_min (sp n) dp
  have tt : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [min_eq_left dp.le] using st.min (tendsto_const_nhds (x:=δ)),
      Eventually.of_forall fun n => (tp n).ne'⟩
  let v := fun n => u + t n • p
  have vm (n) : v n ∈ B := stay (mem_closedBall_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_pos (tp n)];exact min_le_right _ _))
  let W := fun n x => (t n)⁻¹ • (F (v n,x) j - F (u,x) j)
  apply DominatedPatch.closed (F:=W) _ hk
  constructor
  · exact fun n x hx => ((cl _ (sub (vm n)) x hx).sub (cl _ (sub m) x hx)).smul _
  · filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    have d := (h (u,x) ⟨sub m,hx⟩).differentiableAt one_ne_zero
    have a := (hasLineDerivAt_iff_tendsto_slope_zero.mp
      (d.hasFDerivAt.hasLineDerivAt (p,(0:C2)))).comp tt
    have b := (continuous_apply j).continuousAt.tendsto.comp a
    simpa [Function.comp_def,Prod.mk_add_mk,Prod.smul_mk,W,v] using b
  · refine ⟨fun _ => (L * ‖p‖)^2,continuousOn_const.integrableOn_compact hk,?_⟩
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    intro n
    have cv := (convex_closedBall u r).prod (convex_singleton x)
    have inc : B ×ˢ ({x} : Set C2) ⊆ B ×ˢ S := Set.prod_mono Subset.rfl (singleton_subset_iff.mpr hx)
    have e := cv.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=F) (C:=L)
      (fun z hz => (h z ⟨sub hz.1,(inc hz).2⟩).differentiableAt one_ne_zero)
      (fun z hz => bd (mem_image_of_mem _ (inc hz)))
      (show (u,x) ∈ B ×ˢ ({x} : Set C2) from ⟨m,rfl⟩)
      (show (v n,x) ∈ B ×ˢ ({x} : Set C2) from ⟨vm n,rfl⟩)
    rw [Prod.norm_def] at e
    simp only [v,Prod.fst_sub,Prod.snd_sub,add_sub_cancel_left,sub_self,norm_zero,
      norm_smul,Real.norm_eq_abs,abs_of_pos (tp n)] at e
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    unfold W
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (tp n),inv_mul_le_iff₀ (tp n)]
    apply (norm_le_pi_norm (F (v n,x) - F (u,x)) j).trans
    exact e.trans (by rw [max_eq_left (mul_nonneg (tp n).le (norm_nonneg p))]; exact le_of_eq (by ring))

end Ricci5.Kummer.Forms.IndependentMarking
