import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitModeTripleRate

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
local instance instModeRateCoverTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D d θ K : ℝ}
  {M : Labels → IndependentMarking} {A : Labels → Mat} {T : CorrectionMap}
  {J G : ℕ → ℝ} {s : Labels → ModeSlice P R} {S : Set Labels}


def ModeSlice.orbitSite (b : ModeSite) (w : ModeSlice P R) : ChartTriple :=
  b.correction w.seq 0

theorem gain_le_square {a : ℝ} (ha : 0 < a) (le : a ≤ 1) : gain a ≤ a^2 := by
  unfold gain
  exact (Real.rpow_le_rpow_of_exponent_ge ha le
    (by norm_num : ((2:ℕ):ℝ) ≤ 77/32)).trans_eq (Real.rpow_natCast _ _)

theorem rates_of_cover
    (data : VariationData M A T P (closedBall 0 d))
    (joint : JointSmoothFamily M A T d)
    (atlas : ∀ u, (M u).atlas = P) (hd : 0 < d)
    (small : R^8 ≤ coreRadius ∧ R^8 ≤ m)
    (jp : 0 ≤ J 0) (op : IsOpen S) (sub : S ⊆ ball (0:Labels) (d/2))
    (seed : ∀ u ∈ S, VariationSeed M A T u m D R θ K G)
    (first : ∀ u ∈ S, FirstCover M T u R θ J)
    (matchAt : ∀ u ∈ S, (s u).M = M u ∧ (s u).A = A u ∧
      (s u).seq = correctionOrbit T u ∧ (s u).inBand m D) :
    ModeTripleRate s S m D (G 0 + J 0) ∧
    SiteRate ModeSlice.orbitSite s S m D (J 0 * (R^8)^2) := by
  suffices h : ∀ u ∈ S, ∀ y : Resolved, ∃ z : ScaleChart m D,
      z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧
      (let f := fun w => (s w).onSite z.site
       DifferentiableAt ℝ f u ∧ ∀ v : Labels, ‖v‖ ≤ 1 → ‖fderiv ℝ f u v‖ ≤ G 0 + J 0) ∧
      (let f := fun w => (s w).orbitSite z.site
       DifferentiableAt ℝ f u ∧ ∀ v : Labels, ‖v‖ ≤ 1 → ‖fderiv ℝ f u v‖ ≤ J 0 * (R^8)^2) by
    constructor <;> intro u hu y <;> obtain ⟨z,l,q,e,x,t⟩ := h u hu y
    · exact ⟨z,l,q,e,x⟩
    · exact ⟨z,l,q,e,t⟩
  intro u hu y
  obtain ⟨em,ea,es,band⟩ := matchAt u hu
  obtain ⟨i,inst,o,r,t,eq,rp,tp,dom,geom,bd⟩ := first u hu y
  let z : ScaleChart m D := ⟨(s u).M,(s u).p,(s u).σ,(s u).A,(s u).realises,
    (s u).det,(s u).normed,R^8,pow_pos (s u).pos 8,band,y,i,inst,o,r,t,eq,rp,tp,
    by rw [em]; exact dom,by
      cases i with
      | cap => exact geom
      | window => exact ⟨geom.1,geom.2.2⟩⟩
  refine ⟨z,rfl,(s u).atlas,rfl,?_⟩
  let W := z.site.background M A
  let X := fun w : Labels × C2 => z.site.correction (correctionOrbit T w.1) w.2
  have hx : (0:C2) ∈ modeBall := mem_ball_self (by norm_num)
  have hw : DifferentiableAt ℝ W (u,0) :=
    (data.background_reg hd z.site _ ⟨sub hu,hx⟩).differentiableAt (by simp)
  have cx := (joint z.site (z.common em atlas _)).1
  have xd : DifferentiableAt ℝ X (u,0) :=
    (cx.contDiffAt ((spatialDomain_open _).mem_nhds (show (u,(0:C2)) ∈ spatialDomain (d/2)
      from ⟨sub hu,hx⟩))).differentiableAt (by simp)
  have xb (v : Labels) (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ X (u,0) (v,0)‖ ≤ J 0 * z.weight := by
    have a := (bd v hv 0 0 (mem_ball_self (by norm_num))).1
    rw [norm_iteratedFDeriv_zero,mul_div_assoc] at a
    exact a
  refine ⟨?_,?_⟩
  ·
    let f := fun w => (s w).onSite z.site
    have fe : f =ᶠ[𝓝 u] (W+X) ∘ (fun w : Labels => (w,(0:C2))) := by
      filter_upwards [op.mem_nhds hu] with w hw'
      obtain ⟨a,b,c,_⟩ := matchAt w hw'
      unfold f ModeSlice.onSite
      rw [a,b,c]
      rfl
    have df := (hw.hasFDerivAt.add xd.hasFDerivAt).comp u
      ((hasFDerivAt_id (𝕜:=ℝ) u).prodMk (hasFDerivAt_const (0:C2) u))
    have dh := df.congr_of_eventuallyEq fe
    refine ⟨dh.differentiableAt,?_⟩
    intro v hv
    rw [dh.fderiv]
    change ‖fderiv ℝ W (u,0) (v,0) + fderiv ℝ X (u,0) (v,0)‖ ≤ _
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact (seed u hu z em ea rfl v hv).1 0 0 hx [] (by simp [Short]) le_rfl
    · exact (xb v hv).trans (mul_le_of_le_one_right jp (z.weight_le_one small))
  · let f := fun w => (s w).orbitSite z.site
    have fe : f =ᶠ[𝓝 u] X ∘ (fun w : Labels => (w,(0:C2))) := by
      filter_upwards [op.mem_nhds hu] with w hw'
      unfold f ModeSlice.orbitSite
      rw [(matchAt w hw').2.2.1]
      rfl
    have df := xd.hasFDerivAt.comp u
      ((hasFDerivAt_id (𝕜:=ℝ) u).prodMk (hasFDerivAt_const (0:C2) u))
    have dh := df.congr_of_eventuallyEq fe
    refine ⟨dh.differentiableAt,?_⟩
    intro v hv
    rw [dh.fderiv]
    exact (xb v hv).trans (mul_le_mul_of_nonneg_left (z.weight_gain.trans
      (gain_le_square z.ha (small.1.trans core_le_one))) jp)

theorem ModeTripleRate.of_cover
    (data : VariationData M A T P (closedBall 0 d))
    (joint : JointSmoothFamily M A T d)
    (atlas : ∀ u, (M u).atlas = P) (hd : 0 < d)
    (small : R^8 ≤ coreRadius ∧ R^8 ≤ m)
    (jp : 0 ≤ J 0) (op : IsOpen S) (sub : S ⊆ ball (0:Labels) (d/2))
    (seed : ∀ u ∈ S, VariationSeed M A T u m D R θ K G)
    (first : ∀ u ∈ S, FirstCover M T u R θ J)
    (matchAt : ∀ u ∈ S, (s u).M = M u ∧ (s u).A = A u ∧
      (s u).seq = correctionOrbit T u ∧ (s u).inBand m D) :
    ModeTripleRate s S m D (G 0 + J 0) := by
  exact (rates_of_cover data joint atlas hd small jp op sub seed first matchAt).1

theorem SiteRate.comp {Y : ModeSite → ModeSlice P R → ChartTriple} {B L : ℝ} (h : SiteRate Y s S m D B)
    {f : Labels → Labels} {U : Set Labels} (bp : 0 ≤ B)
    (hf : ∀ u ∈ U, f u ∈ S ∧ DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u‖ ≤ L) :
    SiteRate Y (s ∘ f) U m D (B*L) := by
  intro u hu y
  obtain ⟨a,b,c⟩ := hf u hu
  obtain ⟨z,ha,hm,hy,g,k⟩ := h _ a y
  refine ⟨z,ha,hm,hy,(g.comp u b),?_⟩
  intro v hv
  let F := fun w => Y z.site (s w)
  have op : ‖fderiv ℝ F (f u)‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm bp
    exact fun w hw => k w hw.le
  change ‖fderiv ℝ (F ∘ f) u v‖ ≤ _
  rw [fderiv_comp u g b,ContinuousLinearMap.comp_apply]
  have a' := (fderiv ℝ f u).le_opNorm v
  have l : ‖fderiv ℝ f u v‖ ≤ L := a'.trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans c)
  exact ((fderiv ℝ F (f u)).le_opNorm _).trans (mul_le_mul op l (norm_nonneg _) bp)

theorem ModeTripleRate.comp {B L : ℝ} (h : ModeTripleRate s S m D B)
    {f : Labels → Labels} {U : Set Labels} (bp : 0 ≤ B)
    (hf : ∀ u ∈ U, f u ∈ S ∧ DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u‖ ≤ L) :
    ModeTripleRate (s ∘ f) U m D (B*L) := by
  exact SiteRate.comp (Y:=ModeSlice.onSite) h bp hf

theorem shift_rate_at {a : ℝ} {p u : Labels} (ha : a ≤ 1) (hp : 0 ≤ a)
    (h : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift a p) u) {C : ℝ} (cp : 0 ≤ C)
    (b : ‖iteratedFDeriv ℝ 1 (preimageShift a p - id) u‖ ≤ C * a^4) :
    ‖fderiv ℝ (preimageShift a p) u‖ ≤ C + 1 := by
  rw [norm_iteratedFDeriv_one,fderiv_sub (h.differentiableAt (by simp)) differentiableAt_id,
    fderiv_id] at b
  have l := b.trans (mul_le_of_le_one_right cp (pow_le_one₀ hp ha))
  let L := ContinuousLinearMap.id ℝ Labels
  have i : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul]
    exact le_rfl
  exact (norm_le_norm_sub_add _ L).trans (add_le_add l i)

end Ricci5.Kummer.Forms.IndependentMarking
