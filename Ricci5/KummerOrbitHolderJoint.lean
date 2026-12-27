import Ricci5.KummerOrbitHolderDerivative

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


theorem joint_cOne {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Labels × C2)} (op : IsOpen U) (f : Labels → C2 → E)
    (par : ∀ z ∈ U, DifferentiableAt ℝ (fun v => f v z.2) z.1 ∧
      ContinuousAt (fun a : Labels × C2 => fderiv ℝ (fun v => f v a.2) a.1) z)
    (spa : ∀ z ∈ U, DifferentiableAt ℝ (f z.1) z.2)
    (ct : ContinuousOn (fun a : Labels × C2 => iteratedFDeriv ℝ 1 (f a.1) a.2) U) :
    ContDiffOn ℝ 1 (fun z : Labels × C2 => f z.1 z.2) U := by
  let D := fun u x => fderiv ℝ (fun v => f v x) u
  let B := fun u x => fderiv ℝ (f u) x
  have cb (z) (hz : z ∈ U) : ContinuousAt (fun a : Labels × C2 => B a.1 a.2) z := by
    have e : (fun a : Labels × C2 => B a.1 a.2) =
        (continuousMultilinearCurryFin1 ℝ C2 E) ∘
          (fun a : Labels × C2 => iteratedFDeriv ℝ 1 (f a.1) a.2) := by
      funext a
      apply ContinuousLinearMap.ext
      intro v
      exact (iteratedFDeriv_one_apply (𝕜:=ℝ) (f:=f a.1) (x:=a.2) (fun _ => v)).symm
    rw [e]
    exact (continuousMultilinearCurryFin1 ℝ C2 E).continuous.continuousAt.comp
      (ct.continuousAt (op.mem_nhds hz))
  have df (z) (hz : z ∈ U) : HasFDerivAt (fun a : Labels × C2 => f a.1 a.2)
      ((D z.1 z.2).coprod (B z.1 z.2)) z := by
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (f:=f) (f₁:=D) (f₂:=B)
    · filter_upwards [op.mem_nhds hz] with y hy using (par y hy).1.hasFDerivAt
    · filter_upwards [op.mem_nhds hz] with y hy using (spa y hy).hasFDerivAt
    · exact (par z hz).2
    · exact cb z hz
  rw [show (1:WithTop ℕ∞) = 0+1 from (zero_add _).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen op,contDiffOn_zero]
  refine ⟨fun z hz => (df z hz).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply ContinuousOn.congr (f:=fun z : Labels × C2 => (D z.1 z.2).coprod (B z.1 z.2))
    _ (fun z hz => (df z hz).fderiv)
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_clm_apply.mpr
  intro p
  exact ((par z hz).2.clm_apply continuousAt_const).add ((cb z hz).clm_apply continuousAt_const)


variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {d : ℝ}

theorem VariationData.correction_joint (a : VariationData M A T P (closedBall 0 d))
    (dp : 0 < d) (b : ModeSite) (act : ∀ u ∈ closedBall (0:Labels) d, b.active (M u))
    (ct : ContinuousOn (fun z : Labels × C2 =>
      iteratedFDeriv ℝ 1 (b.correction (correctionOrbit T z.1)) z.2) (closedBall 0 d ×ˢ modeBall)) :
    ContDiffOn ℝ 1 (fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2)
      (ball 0 (d/2) ×ˢ modeBall) := by
  let f := b.correction ∘ correctionOrbit T
  let S := closedBall (0:Labels) (d/2)
  have sub : S ⊆ closedBall (0:Labels) d := closedBall_subset_closedBall (by linarith)
  obtain ⟨X,m,_⟩ := a.cubic b act
  have inc : ball (0:Labels) (d/2) ⊆ closedBall (0:Labels) d := ball_subset_closedBall.trans sub
  apply joint_cOne (isOpen_ball.prod isOpen_ball) f _ _
    (ct.mono (Set.prod_mono inc Subset.rfl))
  · intro z hz
    obtain ⟨r,rp,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hz.2)
    let K := closedBall z.2 r
    have mK : K ∈ 𝓝 z.2 := closedBall_mem_nhds _ rp
    have mS : S ∈ 𝓝 z.1 := mem_of_superset (isOpen_ball.mem_nhds hz.1) ball_subset_closedBall
    obtain ⟨L,_,h⟩ := a.superlinear dp b (fun v hv => act v (sub hv)) (isCompact_closedBall _ _) inside
    have cv : ContinuousOn (fun t : Labels × C2 => f t.1 t.2) (S ×ˢ K) :=
      m.joint.mono (Set.prod_mono sub inside)
    have cf : ContinuousOn (fun v => f v z.2) S :=
      cv.comp (f:=fun v : Labels => (v,z.2)) (continuousOn_id.prodMk continuousOn_const)
        (fun _ hv => ⟨hv,mem_of_mem_nhds mK⟩)
    exact ⟨((h z.2 (mem_of_mem_nhds mK)).differentiable (by norm_num)
      mS (cf.continuousAt mS)).1,joint_parameter_derivative mS mK cv (by norm_num : (1:ℝ)<147/125) h⟩
  · intro z hz
    exact (m.regular _ (inc hz.1) _ hz.2).differentiableAt (by simp)

def JointCOne (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (d : ℝ) : Prop :=
  ∀ b : ModeSite, (∀ u ∈ closedBall (0:Labels) d, b.active (M u)) →
    let U := ball (0:Labels) (d/2) ×ˢ modeBall
    let V := fun z : Labels × C2 => b.triple (M z.1) (A z.1) (correctionOrbit T z.1) z.2
    ContDiffOn ℝ 1 (fun z : Labels × C2 => b.correction (correctionOrbit T z.1) z.2) U ∧
    ContDiffOn ℝ 1 V U ∧ ∀ p q : C2, ContDiffOn ℝ 1 (fun z => tripleMetric (V z) p q) U

theorem VariationData.joint_cOne (a : VariationData M A T P (closedBall 0 d))
    (dp : 0 < d)
    (ct : ∀ b : ModeSite, ContinuousOn (fun z : Labels × C2 =>
      iteratedFDeriv ℝ 1 (b.correction (correctionOrbit T z.1)) z.2) (closedBall 0 d ×ˢ modeBall)) :
    JointCOne M A T d := by
  intro b act U V
  have sub : ball (0:Labels) (d/2) ⊆ closedBall (0:Labels) d :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have op : IsOpen U := isOpen_ball.prod isOpen_ball
  have h := a.correction_joint dp b act (ct b)
  have v : ContDiffOn ℝ 1 V U := by
    intro z hz
    have s := (a.joint _ (sub hz.1) b.i b.o b.r b.t z.2).2
    exact ((s.of_le (m:=1) (by simp)).add (h.contDiffAt (op.mem_nhds hz))).contDiffWithinAt
  have unit (z) (hz : z ∈ U) : UnitWedge (V z) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pt⟩ := a.sol _ (sub hz.1)
    exact unitWedge_of_gram b.i (pt.local_gram b.i b.o b.hr b.ht (act _ (sub hz.1) hz.2))
  refine ⟨h,v,?_⟩
  intro p q
  have c : ContDiffOn ℝ 1 (fun z => canonicalMetric (V z) p q) U :=
    fun z hz => ((((unit z hz).definite.metric_smooth p q).of_le (m:=1) (by simp)).comp z
      (v.contDiffAt (op.mem_nhds hz))).contDiffWithinAt
  exact c.congr (fun z hz => by rw [(unit z hz).canonical_eq])

end Ricci5.Kummer.Forms.IndependentMarking
