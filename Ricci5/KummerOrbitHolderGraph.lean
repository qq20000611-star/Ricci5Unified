import Ricci5.KummerOrbitInterpolationFamily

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


/-- The derivative of a smooth constraint controls all secants to a continuous
solution graph, uniformly in the base point on a convex compact set. -/
theorem graph_quadratic {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} (cp : IsCompact S) (cv : Convex ℝ S)
    {X : E → F} (cx : ContinuousOn X S) {f : E × F → G}
    (sm : ∀ u ∈ S, ∀ Y, ContDiffAt ℝ ∞ f (u,Y))
    {c : G} (sol : ∀ u ∈ S, f (u,X u) = c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ∀ r : ℝ,
      dist (v,X v) (u,X u) ≤ r → dist (w,X w) (u,X u) ≤ r →
      ‖fderiv ℝ f (u,X u) (w-v,X w-X v)‖ ≤ B * r * max ‖w-v‖ ‖X w-X v‖ := by
  obtain ⟨B,bd⟩ := cp.bddAbove_image cx.norm
  let U := S ×ˢ closedBall (0:F) B
  have cu : IsCompact U := cp.prod (isCompact_closedBall _ _)
  have vu : Convex ℝ U := cv.prod (convex_closedBall _ _)
  have mem (u) (hu : u ∈ S) : (u,X u) ∈ U :=
    ⟨hu,mem_closedBall_zero_iff.mpr (bd (mem_image_of_mem _ hu))⟩
  have df (z) (hz : z ∈ U) : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    (sm z.1 hz.1 z.2).fderiv_right (by simp)
  have ct : ContinuousOn (fun z => ‖fderiv ℝ (fderiv ℝ f) z‖) U := fun z hz =>
    ((df z hz).fderiv_right (m:=0) (by simp)).continuousAt.norm.continuousWithinAt
  obtain ⟨L,le⟩ := cu.bddAbove_image ct
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro u hu v hv w hw r dv dw
  have co := vu.inter (convex_closedBall (u,X u) r)
  have b := co.norm_image_sub_le_of_norm_fderiv_le' (f:=f)
    (φ:=fderiv ℝ f (u,X u)) (C:=max L 0*r)
    (fun z hz => (sm z.1 hz.1.1 z.2).differentiableAt (by simp))
    (fun z hz => by
      apply (vu.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ) (f:=fderiv ℝ f)
        (C:=max L 0) (fun w hw => (df w hw).differentiableAt one_ne_zero)
        (fun w hw => (le (mem_image_of_mem _ hw)).trans (le_max_left _ _)) (mem u hu) hz.1).trans
      exact mul_le_mul_of_nonneg_left (by rw [←dist_eq_norm];exact hz.2) (le_max_right _ _))
    (show (v,X v) ∈ U ∩ closedBall (u,X u) r from ⟨mem v hv,dv⟩)
    (show (w,X w) ∈ U ∩ closedBall (u,X u) r from ⟨mem w hw,dw⟩)
  rw [sol w hw,sol v hv,sub_self,zero_sub,norm_neg,Prod.norm_def] at b
  exact b


local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem balance_quadratic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (cp : IsCompact S) (cv : Convex ℝ S)
    {W X : E → ChartTriple} (cx : ContinuousOn X S)
    (sm : ∀ u ∈ S, ContDiffAt ℝ ∞ W u)
    (j : Fin 3) {c : Period} (sol : ∀ u ∈ S, balanceRow j (W u) (X u) = c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ∀ r : ℝ,
      dist (v,X v) (u,X u) ≤ r → dist (w,X w) (u,X u) ≤ r →
      ‖balanceVariation j (W u) (X u) (fderiv ℝ W u (w-v)) (X w-X v)‖ ≤
        B * r * max ‖w-v‖ ‖X w-X v‖ := by
  let _ := two_finite
  let F : E × ChartTriple → ChartTriple := W ∘ Prod.fst
  let f := fun z : E × ChartTriple => balanceRow j (F z) z.2
  have h (u) (hu : u ∈ S) (Y) : ContDiffAt ℝ ∞ f (u,Y) := by
    have a : ContDiffAt ℝ ∞ F (u,Y) := (sm u hu).comp _ contDiffAt_fst
    have r : ContDiff ℝ ∞ (fun X => crossRow j X) := by
      exact ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=ChartTriple) (F:=ChartTriple →L[ℝ] Period) (crossRow j)
    have b := r.contDiffAt.comp (u,Y) a
    have d := (r.comp contDiff_snd).contDiffAt (x:=(u,Y))
    exact (d.clm_apply a).add (((b.clm_apply a).add (d.clm_apply contDiffAt_snd)).const_smul _)
  obtain ⟨δ,dp,bd⟩ := graph_quadratic cp cv cx h sol
  refine ⟨δ,dp,?_⟩
  intro u hu v hv w hw R dv dw
  have b := bd u hu v hv w hw R dv dw
  have a : HasFDerivAt F ((fderiv ℝ W u).comp (ContinuousLinearMap.fst ℝ E ChartTriple))
      (u,X u) := ((sm u hu).differentiableAt (by simp)).hasFDerivAt.comp _ hasFDerivAt_fst
  unfold f at b
  rw [balanceRow_fderiv a.differentiableAt differentiableAt_snd, a.fderiv,
    hasFDerivAt_snd.fderiv] at b
  exact b



variable {M : Labels → IndependentMarking} {A : Labels → Mat}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels} {α : ℝ}

def HolderResidual (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels) (α : ℝ) :=
  ∀ b : ModeSite, (∀ u ∈ S, b.active (M u)) →
    ∀ K : Set C2, IsCompact K → Convex ℝ K → K ⊆ modeBall → ∀ j : Fin 3,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc (0:ℝ) 1,
      ∀ u ∈ S, ∀ v ∈ S, dist v u ≤ r → ∀ w ∈ S, dist w u ≤ r → ∀ x ∈ K,
        ‖secantRow b M A T j u v w x‖ ≤ B * r^α *
          max ‖w-v‖ ‖b.correction (correctionOrbit T w) x - b.correction (correctionOrbit T v) x‖

theorem CorrectionHolder.residual (h : CorrectionHolder M T S α) (hp : α ∈ Ioc (0:ℝ) 1)
    (cv : CorrectionContinuous T S) (cp : IsCompact S) (co : Convex ℝ S)
    (joint : ∀ u ∈ S, JointModel M A u)
    (pt : ∀ u ∈ S, ∃ a k q d h, (M u).PointwiseSolution (A u) a k q d h (correctionOrbit T u)) :
    HolderResidual M A T S α := by
  intro b act K ck vk sub j
  let W := b.background M A
  let X := fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2
  have sm (z) (hz : z ∈ S ×ˢ K) : ContDiffAt ℝ ∞ W z :=
    (joint z.1 hz.1 b.i b.o b.r b.t z.2).2
  have sol (z) (hz : z ∈ S ×ˢ K) : balanceRow j (W z) (X z) =
      fun k => (1:Mat) j k * Complex.normSq b.i.areaCoefficient := by
    obtain ⟨_,_,_,_,_,m⟩ := pt _ hz.1
    exact m.balance_row b (act _ hz.1) (sub hz.2) j
  obtain ⟨C,cn,bd⟩ := balance_quadratic (X:=X) (cp.prod ck) (co.prod vk)
    ((cv b).mono (Set.prod_mono Subset.rfl sub)) sm j sol
  obtain ⟨L,ln,lip⟩ := h b act K ck sub
  refine ⟨C*(1+L),by positivity,?_⟩
  intro r hr u hu v hv dv w hw dw x hx
  have g (a) (ha : a ∈ S) (d : dist a u ≤ r) :
      dist ((a,x),X (a,x)) ((u,x),X (u,x)) ≤ (1+L)*r^α := by
    simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    rw [dist_eq_norm,dist_eq_norm]
    rw [dist_eq_norm] at d
    apply max_le
    · exact (d.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 hp.2)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hr.1.le _) (by linarith))
    · exact (lip a ha u hu x hx).trans (mul_le_mul (by linarith)
        (Real.rpow_le_rpow (norm_nonneg _) d hp.1.le) (by positivity) (by positivity))
  have m := bd (u,x) ⟨hu,hx⟩ (v,x) ⟨hv,hx⟩ (w,x) ⟨hw,hx⟩ _ (g v hv dv) (g w hw dw)
  rw [show (w,x)-(v,x) = (w-v,(0:C2)) by simp,Prod.norm_def,←mul_assoc C] at m
  simp only [norm_zero,max_eq_left (norm_nonneg _)] at m
  exact m

end Ricci5.Kummer.Forms.IndependentMarking
