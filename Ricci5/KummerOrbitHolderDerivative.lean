import Ricci5.KummerOrbitHolderSlope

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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set Labels} {f : Labels → E} {β L : ℝ} {u : Labels}

theorem ParallelPower.differentiable (h : ParallelPower f S β L) (bp : 1 < β)
    (hu : S ∈ 𝓝 u) (cf : ContinuousAt f u) :
    DifferentiableAt ℝ f u ∧ ∀ p, fderiv ℝ f u p = powerLimit f u p := by
  let D : Labels →+ E := {
    toFun := powerLimit f u
    map_zero' := by
      have e := h.limit_add bp hu 0 0
      rw [add_zero] at e
      exact (add_left_cancel (show powerLimit f u 0 + powerLimit f u 0 =
        powerLimit f u 0 + 0 by rw [←e,add_zero]))
    map_add' := h.limit_add bp hu }
  obtain ⟨R,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let B := L / (1-powerRatio β)
  have ex {p : Labels} (hp : p ∈ closedBall 0 (min 1 R)) :
      ‖f (u+p)-f u-D p‖ ≤ B*‖p‖^β := by
    obtain ⟨l,r⟩ := le_min_iff.mp (mem_closedBall_zero_iff.mp hp)
    exact h.expansion bp hu l ((closedBall_subset_closedBall r).trans sub)
  have b0 := one_pos.trans bp
  have ct : Continuous D := by
    apply continuous_of_continuousAt_zero
    have a : Tendsto (fun p => f (u+p)-f u) (𝓝 (0:Labels)) (𝓝 0) := by
      have e : Tendsto (fun p : Labels => u+p) (𝓝 0) (𝓝 u) := by
        simpa using (tendsto_const_nhds (x:=u)).add (show Tendsto (@id Labels) (𝓝 0) (𝓝 0) from tendsto_id)
      simpa using (cf.tendsto.comp e).sub_const (f u)
    have t : Tendsto (fun p : Labels => B*‖p‖^β) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow b0.ne'] using
        ((continuous_id.norm.rpow_const (fun _ => Or.inr b0.le)).tendsto (0:Labels)).const_mul B
    have e : Tendsto (fun p => f (u+p)-f u-D p) (𝓝 0) (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.mono (closedBall_mem_nhds (0:Labels) (lt_min one_pos rp) : ∀ᶠ p in 𝓝 (0:Labels),
          p ∈ closedBall 0 (min 1 R)) fun _ hp => ex hp) t
    simpa [ContinuousAt,Function.comp_def] using a.sub e
  let A := D.toRealLinearMap ct
  have der : HasFDerivAt f A u := by
    rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε ep
    have t : Tendsto (fun v : Labels => B*‖v-u‖^(β-1)) (𝓝 u) (𝓝 0) := by
      simpa [Real.zero_rpow (sub_pos.mpr bp).ne'] using
        (((continuous_id.sub (continuous_const (y:=u))).norm.rpow_const
          (fun _ => Or.inr (sub_pos.mpr bp).le)).tendsto u).const_mul B
    filter_upwards [t.eventually (gt_mem_nhds ep),closedBall_mem_nhds u (lt_min one_pos rp)]
      with v hv hl
    have l := ex (p:=v-u) (by rw [mem_closedBall_zero_iff,←dist_eq_norm];exact hl)
    rw [add_sub_cancel] at l
    apply l.trans
    have eq : ‖v-u‖^β = ‖v-u‖^(β-1)*‖v-u‖ := by
      rw [←Real.rpow_add_one' (norm_nonneg _) (show β-1+1 ≠ 0 by linarith),sub_add_cancel]
    rw [eq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)
  exact ⟨der.differentiableAt,fun p => by rw [der.fderiv];rfl⟩


theorem ParallelPower.error (h : ParallelPower f S β L) (bp : 1 < β)
    (hu : S ∈ 𝓝 u) (cf : ContinuousAt f u) (p : Labels) (n : ℕ)
    (sm : (1/2:ℝ)^n * ‖p‖ ≤ 1) (inside : closedBall u ((1/2:ℝ)^n * ‖p‖) ⊆ S) :
    dist (powerSlope f u p n) (fderiv ℝ f u p) ≤
      (L/(1-powerRatio β))*‖p‖^β * powerRatio β ^ n := by
  let v := (1/2:ℝ)^n • p
  have nv : ‖v‖ = (1/2:ℝ)^n * ‖p‖ := by
    unfold v;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have m := h.expansion bp hu (p:=v) (by rwa [nv]) (by rwa [nv])
  rw [←(h.differentiable bp hu cf).2,nv] at m
  have e : (2:ℝ)^n • fderiv ℝ f u v = fderiv ℝ f u p := by
    rw [←map_smul,show (2:ℝ)^n • v = p by
      unfold v;rw [smul_smul,←mul_pow];norm_num]
  rw [dist_eq_norm,←e,powerSlope,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),←powerRatio_eq _ _ _ (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left m (by positivity)

theorem joint_parameter_derivative {F : Labels → C2 → E}
    {U : Set C2} {x : C2} (ns : S ∈ 𝓝 u) (nu : U ∈ 𝓝 x)
    (cf : ContinuousOn (fun z : Labels × C2 => F z.1 z.2) (S ×ˢ U))
    (bp : 1 < β) (h : ∀ y ∈ U, ParallelPower (fun v => F v y) S β L) :
    ContinuousAt (fun z : Labels × C2 => fderiv ℝ (fun v => F v z.2) z.1) (u,x) := by
  apply continuousAt_clm_apply.mpr
  intro p
  obtain ⟨R,rp,sub⟩ := Metric.nhds_basis_ball.mem_iff.mp ns
  let V := ball u (R/2) ×ˢ U
  have nv : V ∈ 𝓝 (u,x) := prod_mem_nhds (ball_mem_nhds _ (by positivity)) nu
  have bound (v : Labels) (hv : v ∈ ball u (R/2)) :
      closedBall v (R/2) ⊆ S := by
    intro w hw
    apply sub
    rw [mem_ball]
    linarith only [mem_ball.mp hv,mem_closedBall.mp hw,dist_triangle w v u]
  have ct (v : Labels) (hv : S ∈ 𝓝 v) (y : C2) (hy : y ∈ U) :
      ContinuousAt (fun t => F t y) v := by
    have co : ContinuousOn (fun t => F t y) S :=
      cf.comp (f:=fun t : Labels => (t,y)) (continuousOn_id.prodMk continuousOn_const)
        (fun _ ht => ⟨ht,hy⟩)
    exact co.continuousAt hv
  have nn : 0 ≤ powerRatio β := by unfold powerRatio;positivity
  have lim : Tendsto (fun n : ℕ => L/(1-powerRatio β)*‖p‖^β * powerRatio β ^ n)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one nn (powerRatio_lt bp)).const_mul
      (L/(1-powerRatio β)*‖p‖^β)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨n,hn,sm⟩ := ((lim.eventually (gt_mem_nhds (by positivity : 0 < ε/3))).and
    ((shrinking_radius ‖p‖).eventually (gt_mem_nhds (lt_min one_pos (by positivity : 0 < R/2))))).exists
  let g := fun z : Labels × C2 => powerSlope (fun v => F v z.2) z.1 p n
  have est (z : Labels × C2) (hz : z ∈ V) :
      dist (g z) (fderiv ℝ (fun v => F v z.2) z.1 p) < ε/3 := by
    have m := mem_of_superset (closedBall_mem_nhds _ (by positivity : 0 < R/2)) (bound _ hz.1)
    exact ((h _ hz.2).error bp m (ct _ m _ hz.2) p n (lt_min_iff.mp sm).1.le
      ((closedBall_subset_closedBall (lt_min_iff.mp sm).2.le).trans (bound _ hz.1))).trans_lt hn
  have shift : S ∈ 𝓝 (u+(1/2:ℝ)^n • p) :=
    mem_of_superset (isOpen_ball.mem_nhds (show u+(1/2:ℝ)^n • p ∈ ball u R by
      rw [mem_ball,half_shift];linarith only [(lt_min_iff.mp sm).2,rp])) sub
  have cg : ContinuousAt g (u,x) :=
    (((cf.continuousAt (prod_mem_nhds shift nu)).comp (f:=fun z : Labels × C2 =>
      (z.1+(1/2:ℝ)^n • p,z.2)) (by fun_prop)).sub
        (cf.continuousAt (prod_mem_nhds ns nu))).const_smul _
  filter_upwards [nv,Metric.tendsto_nhds.mp cg.tendsto (ε/3) (by positivity)] with z hz hgz
  have e := est z hz
  rw [dist_comm] at e
  exact (dist_triangle4 _ (g z) (g (u,x)) _).trans_lt
    (by linarith only [e,hgz,est (u,x) (mem_of_mem_nhds nv)])

end Ricci5.Kummer.Forms.IndependentMarking
