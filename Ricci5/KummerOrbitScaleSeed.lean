import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitScaleGram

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
local instance instScaleSeedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst

variable {d D : ℝ}

def ScaleChart.weight (b : ScaleChart d D) := errorSize b.a / physicalWeight b.a b.y

theorem ScaleChart.weight_pos (b : ScaleChart d D) : 0 < b.weight :=
  div_pos (Real.rpow_pos_of_pos b.ha _) (physicalWeight_pos b.ha _)

theorem ScaleChart.weight_sq (b : ScaleChart d D) : b.weight^2 = localError b.a b.y :=
  div_pow _ _ _

theorem flat_source_order (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (w : Torus) [Nonempty (ChartIndex.window w).domain]
    (o : C2) (r : ℝ) (A : Mat) (n : ℕ) {K : ℝ} (kp : 0 ≤ K)
    (dom : closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r) :
    SourceOrder n (M.zoomSeed (.window w) o r r A) K := by
  intro j x hx
  let i := ChartIndex.window w
  have e : M.zoomSeed i o r r A j =ᶠ[𝓝 x]
      fun _ => A⁻¹ *ᵥ ((1/2:ℝ) • (1 - A * 1 * Aᵀ - (0:Mat))) j := by
    filter_upwards [(M.zoomDomain_open i o r r).mem_nhds (dom hx)] with z hz
    let y := i.chart.symm (zoom o r r z)
    obtain ⟨b,hb⟩ := M.density_model h y
    rw [(M.tip b).scale.relativeDensity_exterior (M.active i b hz.2),raw_one] at hb
    change A⁻¹ *ᵥ M.gramForcing A originTriple.val y j = _
    rw [gramForcing,M.axis_gram h,hb,M.origin_quadratic]
  refine ⟨contDiffAt_const.congr_of_eventuallyEq e,?_⟩
  intro l _ ne _
  rw [(jet_germ l e).self_of_nhds,constant_jet ne]
  simpa using kp

def ScaleChart.small (b : ScaleChart d D) := b.a ≤ coreRadius ∧ b.a ≤ d

theorem ScaleChart.seed_order (hD : 0 < D) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ScaleChart d D, b.small →
      SourceOrder n b.seed (K*b.weight^2) := by
  obtain ⟨K,kp,src⟩ := shell_source_order n hD
  refine ⟨K,kp,?_⟩
  intro z hz
  rw [z.weight_sq]
  rcases z with ⟨M,p,s,A,h,det,hn,a,ha,strip,y,i,inst,o,r,t,eq,rp,tp,dom,geom⟩
  obtain ⟨ac,ad⟩ : a ≤ coreRadius ∧ a ≤ d := hz
  change SourceOrder n (M.zoomSeed i o r t A) (K * localError a y)
  cases i with
  | window w =>
    obtain ⟨_,tr⟩ := geom
    subst t
    exact flat_source_order M h w o r A n (mul_nonneg kp (localError_size ha y).1) dom
  | cap b side =>
    obtain ⟨_,ho,hs,rr,tt⟩ := geom
    let q : affineDomain := ⟨o,hs.trans core_three_quarters⟩
    have yz : chartParam b side q = y :=
      ((ChartIndex.cap b side).chart_symm_param q).symm.trans eq
    have sh : a^2 ≤ (M.tip b).scale.S := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (M.tip b).scale.hS.le
      rw [(h b).2.2.1,←pow_mul]
      have au : a ≤ 1 := ac.trans core_le_one
      exact (pow_le_pow_of_le_one ha.le au (by decide : 2 ≤ 2*4)).trans
        (by rw [sq];exact (mul_le_mul_of_nonneg_right ad ha.le).trans (strip b).1)
    have k := src M h det hn ⟨ha,ac⟩ b side q (strip b).2 sh hs ho (θ:=1/64)
      ⟨by norm_num,le_rfl⟩
    dsimp only at k
    rw [yz] at k
    rw [rr,tt]
    exact k


theorem ScaleChart.forcing_smooth (b : ScaleChart d D) (v x : C2) :
    ContDiffAt ℝ ∞ (fun z => b.weight⁻¹ • tangentRhs ((b.model z,0),along v b.model z)) x :=
  (tangentRhs_smooth.contDiffAt.comp x
    (((b.model_smooth x).prodMk (contDiffAt_const (c:=(0:ChartTriple)))).prodMk
      (jet_smooth [v] (b.model_smooth x)))).const_smul _

theorem ScaleChart.forcing_jet (b : ScaleChart d D) {n : ℕ} {K : ℝ}
    (src : SourceOrder (n+1) b.seed (K*b.weight^2)) (kp : 0 ≤ K)
    {v : C2} (hv : ‖v‖ ≤ 1) {l : List C2} (hs : Short l) (hl : l.length ≤ n)
    {x : C2} (hx : x ∈ modeBall) :
    ‖jetList l (fun z => b.weight⁻¹ • tangentRhs ((b.model z,0),along v b.model z)) x‖ ≤
      12 * Real.sqrt K := by
  have sub : modeBall ⊆ closedBall (0:C2) 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 12 * Real.sqrt K)).mpr
  intro j
  let F := fun z => b.weight⁻¹ • tangentRhs ((b.model z,0),along v b.model z)
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => Period) j
  let T := b.weight⁻¹ • b.undo
  have ge : L ∘ F =ᶠ[𝓝 x] T ∘ along v (b.seed j) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    exact congrArg (fun p : Period => b.weight⁻¹ • p)
      (b.forcing_row hz j (src j z (sub hz)).1 v)
  obtain ⟨sm,bd⟩ := src j x (sub hx)
  change ‖L (jetList l F x)‖ ≤ _
  rw [←jet_linear l L (b.forcing_smooth v x),(jet_germ l ge).self_of_nhds,
    jet_linear l T (B:=along v (b.seed j)) (jet_smooth [v] sm)]
  let u := jetList (v::l) (b.seed j) x
  have est : ‖u‖ ≤ Real.sqrt K * b.weight := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) b.weight_pos.le)
    rw [mul_pow,Real.sq_sqrt kp]
    exact bd _ (hs.cons hv) (by simp) (by simp [hl])
  change ‖b.weight⁻¹ • b.undo u‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b.weight_pos),
    inv_mul_le_iff₀ b.weight_pos]
  exact (b.undo_norm u).trans ((mul_le_mul_of_nonneg_left est (by norm_num : (0:ℝ) ≤ 12)).trans
    (by exact le_of_eq (by ring)))


theorem ScaleChart.forcing_mass {ι : Type} (u : ι → ScaleChart d D)
    (sm : ∀ i, (u i).small) (hD : 0 < D) (n : ℕ) :
    UniformMass (scaledForcing (weight ∘ u) (model ∘ u)) n := by
  obtain ⟨K,kp,src⟩ := seed_order (d:=d) hD (n+1)
  apply UniformJetSup.mass _ (fun i x _ => (u i.1).forcing_smooth i.2.val x)
  intro r hr
  refine ⟨(12 * Real.sqrt K)^2,sq_nonneg _,?_⟩
  intro i l hs hl x hx
  exact pow_le_pow_left₀ (norm_nonneg _) ((u i.1).forcing_jet (src _ (sm i.1)) kp
    (mem_closedBall_zero_iff.mp i.2.property) hs hl (closedBall_subset_ball hr.2 hx)) _

end Ricci5.Kummer.Forms.IndependentMarking
