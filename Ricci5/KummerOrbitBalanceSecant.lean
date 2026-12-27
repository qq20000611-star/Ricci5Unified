import Ricci5.KummerOrbitBalanceLocal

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
theorem graph_secant {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} (cp : IsCompact S) (cv : Convex ℝ S)
    {X : E → F} (cx : ContinuousOn X S) {f : E × F → G}
    (sm : ∀ u ∈ S, ∀ Y, ContDiffAt ℝ ∞ f (u,Y))
    {c : G} (sol : ∀ u ∈ S, f (u,X u) = c)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S, ∀ v ∈ S, dist v u < δ →
      ∀ w ∈ S, dist w u < δ →
      ‖fderiv ℝ f (u,X u) (w-v,X w-X v)‖ ≤ ε * max ‖w-v‖ ‖X w-X v‖ := by
  obtain ⟨B,bd⟩ := cp.bddAbove_image cx.norm
  let U := S ×ˢ closedBall (0:F) B
  have cu : IsCompact U := cp.prod (isCompact_closedBall _ _)
  have vu : Convex ℝ U := cv.prod (convex_closedBall _ _)
  have mem (u) (hu : u ∈ S) : (u,X u) ∈ U :=
    ⟨hu,mem_closedBall_zero_iff.mpr (bd (mem_image_of_mem _ hu))⟩
  have ct : ContinuousOn (fderiv ℝ f) U := fun z hz =>
    ((sm z.1 hz.1 z.2).fderiv_right (m:=1) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨r,rp,hr⟩ := Metric.uniformContinuousOn_iff.mp
    (cu.uniformContinuousOn_of_continuous ct) ε ep
  have cg : ContinuousOn (fun u => (u,X u)) S := continuousOn_id.prodMk cx
  obtain ⟨δ,dp,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (cp.uniformContinuousOn_of_continuous cg) r rp
  refine ⟨δ,dp,?_⟩
  intro u hu v hv dv w hw dw
  have co := vu.inter (convex_ball (u,X u) r)
  have b := co.norm_image_sub_le_of_norm_fderiv_le' (f:=f)
    (φ:=fderiv ℝ f (u,X u)) (C:=ε)
    (fun z hz => (sm z.1 hz.1.1 z.2).differentiableAt (by simp))
    (fun z hz => by rw [← dist_eq_norm];exact (hr z hz.1 _ (mem u hu) hz.2).le)
    (show (v,X v) ∈ U ∩ ball (u,X u) r from ⟨mem v hv,hd v hv u hu dv⟩)
    (show (w,X w) ∈ U ∩ ball (u,X u) r from ⟨mem w hw,hd w hw u hu dw⟩)
  rw [sol w hw,sol v hv,sub_self,zero_sub,norm_neg,Prod.norm_def] at b
  exact b


local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem balance_secant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (cp : IsCompact S) (cv : Convex ℝ S)
    {W X : E → ChartTriple} (cx : ContinuousOn X S)
    (sm : ∀ u ∈ S, ContDiffAt ℝ ∞ W u)
    (j : Fin 3) {c : Period} (sol : ∀ u ∈ S, balanceRow j (W u) (X u) = c)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S, ∀ v ∈ S, dist v u < δ →
      ∀ w ∈ S, dist w u < δ →
      ‖balanceVariation j (W u) (X u) (fderiv ℝ W u (w-v)) (X w-X v)‖ ≤
        ε * max ‖w-v‖ ‖X w-X v‖ := by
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
  obtain ⟨δ,dp,bd⟩ := graph_secant cp cv cx h sol ep
  refine ⟨δ,dp,?_⟩
  intro u hu v hv dv w hw dw
  have b := bd u hu v hv dv w hw dw
  have a : HasFDerivAt F ((fderiv ℝ W u).comp (ContinuousLinearMap.fst ℝ E ChartTriple))
      (u,X u) := ((sm u hu).differentiableAt (by simp)).hasFDerivAt.comp _ hasFDerivAt_fst
  unfold f at b
  rw [balanceRow_fderiv a.differentiableAt differentiableAt_snd, a.fderiv,
    hasFDerivAt_snd.fderiv] at b
  exact b


def ModeSite.background (b : ModeSite) (M : Labels → IndependentMarking) (A : Labels → Mat)
    (z : Labels × C2) := (M z.1).approximateTriple (A z.1) b.i b.o b.r b.t z.2

def BalanceSecants (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ S, b.active (M u)) →
    let W := b.background M A
    let X := fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2
    ∀ K : Set C2, IsCompact K → Convex ℝ K → K ⊆ modeBall →
    ∀ j : Fin 3, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ S, ∀ v ∈ S, dist v u < δ → ∀ w ∈ S, dist w u < δ → ∀ x ∈ K,
        ‖balanceVariation j (W (u,x)) (X (u,x)) (fderiv ℝ W (u,x) (w-v,0))
          (X (w,x)-X (v,x))‖ ≤ ε * max ‖w-v‖ ‖X (w,x)-X (v,x)‖

theorem CorrectionContinuous.balance_secants {M : Labels → IndependentMarking}
    {A : Labels → Mat} {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}
    {S : Set Labels} (cv : CorrectionContinuous T S) (cp : IsCompact S) (co : Convex ℝ S)
    (joint : ∀ u ∈ S, JointModel M A u)
    (pt : ∀ u ∈ S, ∃ a k q d h, (M u).PointwiseSolution (A u) a k q d h (correctionOrbit T u)) :
    BalanceSecants M A T S := by
  intro b act W X K ck vk sub j ε ep
  have sm (z) (hz : z ∈ S ×ˢ K) : ContDiffAt ℝ ∞ W z :=
    (joint z.1 hz.1 b.i b.o b.r b.t z.2).2
  have sol (z) (hz : z ∈ S ×ˢ K) : balanceRow j (W z) (X z) =
      fun k => (1:Mat) j k * Complex.normSq b.i.areaCoefficient := by
    obtain ⟨_,_,_,_,_,h⟩ := pt _ hz.1
    exact h.balance_row b (act _ hz.1) (sub hz.2) j
  obtain ⟨δ,dp,bd⟩ := balance_secant (X:=X) (cp.prod ck) (co.prod vk)
    ((cv b).mono (Set.prod_mono Subset.rfl sub)) sm j sol ep
  refine ⟨δ,dp,?_⟩
  intro u hu v hv dv w hw dw x hx
  have q := bd (u,x) ⟨hu,hx⟩ (v,x) ⟨hv,hx⟩ (by simpa [Prod.dist_eq] using dv)
    (w,x) ⟨hw,hx⟩ (by simpa [Prod.dist_eq] using dw)
  rw [show (w,x)-(v,x) = (w-v,(0:C2)) by simp,Prod.norm_def] at q
  simpa only [norm_zero,max_eq_left (norm_nonneg _)] using q

end Ricci5.Kummer.Forms.IndependentMarking
