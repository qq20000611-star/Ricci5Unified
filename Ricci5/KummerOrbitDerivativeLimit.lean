import Ricci5.KummerOrbitPatchConvergence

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set C2} {L : ℝ} {f : ℕ → C2 → E} {g : C2 → E}

omit [NormedSpace ℝ E] in
theorem lip_local_limit (hu : IsOpen U) (lp : 0 ≤ L)
    (lip : ∀ n, ∀ x ∈ U, ∀ y ∈ U, dist (f n x) (f n y) ≤ L * dist x y)
    (cv : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    TendstoLocallyUniformlyOn f g atTop U := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε ep x hx
  let d := ε/3/(L+1)
  have dp : 0 < d := by unfold d; positivity
  refine ⟨ball x d ∩ U,mem_nhdsWithin_of_mem_nhds
    (inter_mem (ball_mem_nhds _ dp) (hu.mem_nhds hx)),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (cv x hx) (ε/3) (by positivity)] with n hn
  intro y hy
  have z : L * dist y x < ε/3 := by
    have a := (lt_div_iff₀ (by positivity : 0 < L+1)).mp (mem_ball.mp hy.1)
    linarith only [a,dist_nonneg (x:=y) (y:=x)]
  have b : dist (g y) (g x) ≤ L * dist y x :=
    le_of_tendsto ((cv y hy.2).dist (cv x hx)) (Eventually.of_forall fun m => lip m y hy.2 x hx)
  rw [dist_comm] at hn
  have a := lip n y hy.2 x hx
  rw [dist_comm (f n y)] at a
  exact (dist_triangle4 _ (g x) (f n x) _).trans_lt (by linarith only [z,b,hn,a])

theorem lip_taylor {x : C2} {d : ℝ} (dp : 0 < d) (sub : closedBall x d ⊆ U)
    (lp : 0 ≤ L) (df : ∀ y ∈ U, DifferentiableAt ℝ g y)
    (lip : ∀ y ∈ U, ∀ z ∈ U, dist (fderiv ℝ g y) (fderiv ℝ g z) ≤ L * dist y z)
    (v : C2) (hv : ‖v‖ = 1) :
    dist (g (x+d • v) - g x) (d • fderiv ℝ g x v) ≤ L*d*d := by
  have h : ‖d • v‖ = d := by rw [norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos dp]
  have mem : x+d • v ∈ closedBall x d := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,h]
  have t := (convex_closedBall x d).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => df z (sub hz))
    (φ:=fderiv ℝ g x) (C:=L*d) (fun z hz => by
      rw [←dist_eq_norm]
      exact (lip z (sub hz) x (sub (mem_closedBall_self dp.le))).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) lp))
    (mem_closedBall_self dp.le) mem
  rw [add_sub_cancel_left,map_smul,h] at t
  rwa [dist_eq_norm]

theorem lip_fderiv_cauchy (hu : IsOpen U) (lp : 0 ≤ L)
    (df : ∀ n, ∀ x ∈ U, DifferentiableAt ℝ (f n) x)
    (lip : ∀ n, ∀ x ∈ U, ∀ y ∈ U,
      dist (fderiv ℝ (f n) x) (fderiv ℝ (f n) y) ≤ L * dist x y)
    (cv : TendstoLocallyUniformlyOn f g atTop U) (x : C2) (hx : x ∈ U) :
    CauchySeq (fun n => fderiv ℝ (f n) x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨r,rp,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  let d := min r (ε/8/(L+1))
  have dp : 0 < d := by unfold d; positivity
  have sub : closedBall x d ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans inside
  have small : L*d ≤ ε/8 := by
    have a := (le_div_iff₀ (by positivity : 0 < L+1)).mp (min_le_right r (ε/8/(L+1)))
    change d*(L+1) ≤ ε/8 at a
    linarith
  have uni := (tendstoLocallyUniformlyOn_iff_forall_isCompact hu).mp cv _ sub
    (isCompact_closedBall _ _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp uni (ε*d/16) (by positivity))
  refine ⟨N,fun n hn m hm => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (b:=ε/2) ?_ (by linarith)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x+d • v
  have hy : y ∈ closedBall x d := by
    unfold y
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,
      Real.norm_eq_abs,abs_of_pos dp]
  have bound (z) (hz : z ∈ closedBall x d) : dist (f n z) (f m z) ≤ ε*d/8 := by
    have a := hN n hn z hz
    rw [dist_comm] at a
    exact (dist_triangle _ (g z) _).trans (by linarith only [a,hN m hm z hz])
  have mid : dist (f n y - f n x) (f m y - f m x) ≤ ε*d/4 := by
    exact (dist_sub_sub_le _ _ _ _).trans (by
      linarith only [bound y hy,bound x (mem_closedBall_self dp.le)])
  have a := lip_taylor dp sub lp (df n) (lip n) v hv
  have b := lip_taylor dp sub lp (df m) (lip m) v hv
  rw [dist_comm] at a
  have le := dist_triangle4 (d • fderiv ℝ (f n) x v) (f n y - f n x)
    (f m y - f m x) (d • fderiv ℝ (f m) x v)
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos dp] at le
  rw [_root_.sub_apply]
  apply le_of_mul_le_mul_left _ dp
  unfold y at mid le
  linarith only [a,b,le,mid,mul_le_mul_of_nonneg_right small dp.le]

theorem lip_derivative_limit [CompleteSpace E] (hu : IsOpen U) (lp : 0 ≤ L)
    (df : ∀ n, ∀ x ∈ U, DifferentiableAt ℝ (f n) x)
    (lip : ∀ n, ∀ x ∈ U, ∀ y ∈ U,
      dist (fderiv ℝ (f n) x) (fderiv ℝ (f n) y) ≤ L * dist x y)
    (cv : TendstoLocallyUniformlyOn f g atTop U) :
    DifferentiableOn ℝ g U ∧ ∀ x ∈ U,
      Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ g x)) := by
  let D := fun x => limUnder atTop (fun n => fderiv ℝ (f n) x)
  have lim (x) (hx : x ∈ U) : Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (D x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (lip_fderiv_cauchy hu lp df lip cv x hx))
  have der (x) (hx : x ∈ U) : HasFDerivAt g (D x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hu
      (lip_local_limit (f:=fun n => fderiv ℝ (f n)) hu lp lip lim)
      (fun n y hy => (df n y hy).hasFDerivAt) (fun y hy => cv.tendsto_at hy) hx
  exact ⟨fun x hx => (der x hx).differentiableAt.differentiableWithinAt,
    fun x hx => by rw [(der x hx).fderiv]; exact lim x hx⟩

def JetLip (U : Set C2) (f : ℕ → C2 → E) (L : ℝ) (k : ℕ) :=
  ∀ n l, Short l → l.length ≤ k → ∀ x ∈ U, ∀ y ∈ U,
    dist (jetList l (f n) x) (jetList l (f n) y) ≤ L * dist x y

theorem JetLip.next {k : ℕ} (lip : JetLip U f L k) (lp : 0 ≤ L)
    {l : List C2} (hs : Short l) (hl : l.length < k)
    (n : ℕ) (x : C2) (hx : x ∈ U) (y : C2) (hy : y ∈ U) :
    dist (fderiv ℝ (jetList l (f n)) x) (fderiv ℝ (jetList l (f n)) y) ≤ L * dist x y := by
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have sh : Short (l ++ [v]) := by
    intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact hs _ h
    rw [List.mem_singleton.mp h,hv]
  have e := lip n _ sh (by simp;omega) x hx y hy
  rw [jet_append,dist_eq_norm] at e
  exact e

theorem JetLip.regular [CompleteSpace E] {k : ℕ} (lip : JetLip U f L k) (lp : 0 ≤ L)
    (hu : IsOpen U) (sm : ∀ n, ∀ x ∈ U, ContDiffAt ℝ ∞ (f n) x)
    (m : ℕ) (l : List C2) (hs : Short l) (hl : l.length + m ≤ k)
    (cv : ∀ x ∈ U, Tendsto (fun n => jetList l (f n) x) atTop (𝓝 (jetList l g x))) :
    ContDiffOn ℝ m (jetList l g) U := by
  induction m generalizing l with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (lip_local_limit (f:=fun n => jetList l (f n)) hu lp
      (fun n => lip n l hs (by omega)) cv).continuousOn
        (Eventually.of_forall (fun n x hx => (jet_smooth l (sm n x hx)).continuousAt.continuousWithinAt)).frequently
  | succ m ih =>
    have uni := lip_local_limit (f:=fun n => jetList l (f n)) hu lp
      (fun n => lip n l hs (by omega)) cv
    obtain ⟨diff,der⟩ := lip_derivative_limit hu lp
      (fun n x hx => (jet_smooth l (sm n x hx)).differentiableAt (by simp))
      (lip.next lp hs (by omega)) uni
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hu]
    refine ⟨diff,by simp,contDiffOn_clm_apply.mpr ?_⟩
    intro v
    let w := ‖v‖⁻¹ • v
    have hw : ‖w‖ ≤ 1 := by
      by_cases e : v = 0
      · simp [w,e]
      exact (norm_smul_inv_norm e).le
    have sh : Short (l ++ [w]) := by
      intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact hs _ h
      rwa [List.mem_singleton.mp h]
    have reg := ih _ sh (by simp;omega) (by
      intro x hx
      simp only [jet_append,jetList,along]
      exact ((ContinuousLinearMap.apply ℝ E w).continuous.tendsto _).comp (der x hx))
    have eq : ‖v‖ • w = v := by
      by_cases e : v = 0
      · simp [e]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr e) _
    rw [jet_append] at reg
    exact (reg.const_smul ‖v‖).congr (fun x _ => by
      change fderiv ℝ (jetList l g) x v = ‖v‖ • fderiv ℝ (jetList l g) x w
      rw [←map_smul,eq])

end
end Ricci5.Kummer.Forms.IndependentMarking
