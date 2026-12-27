import Ricci5.KummerOrbitComparisonOrders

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
local instance instModeOrdersTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D G W C L d : ℝ} {p : Labels}
    {s : Labels → ModeSlice P R} {B : ℕ → ℝ} {b : ModeSite}

def ModeFrameOrders (s : Labels → ModeSlice P R) (S : Set Labels)
    (b : ModeSite) (K N : ℕ → ℝ) : Prop :=
  ∀ u ∈ S, ∀ x ∈ modeBall, ∀ n,
    (∀ j, ‖iteratedFDeriv ℝ n (fun v => b.familyFrame s v x j) u‖ ≤ K n) ∧
    ∀ i, ‖iteratedFDeriv ℝ n (fun v => b.positive (s v) i x) u‖ ≤ (R^8)^2 * N n

theorem SiteJetBound.frame_orders
    (h : SiteJetBound ModeSlice.onSite s (ball 0 d) m D B)
    (bp : ∀ n, 0 ≤ B n) (gp : 0 < G)
    (g : DualSiteBound m D G) (band : ∀ v ∈ ball (0:Labels) d, (s v).inBand m D)
    (wp : 0 < W) (ctrl : ∀ v ∈ ball (0:Labels) d, b.controls (s v) W)
    (act : ∀ v ∈ ball (0:Labels) d, b.active (s v).M)
    (per : ∀ x ∈ ball (0:Labels) d, (s x).AtPeriod (relativePeriod (R^8) p x) L)
    (size : ∀ x ∈ ball (0:Labels) d, ‖p+x‖ ≤ C)
    (tr : b.jointTriple s (ball 0 d)) :
    ModeFrameOrders s (ball 0 d) b (fun n => Real.sqrt (W * gridTripleCost B G n))
      (gridPositiveCost B C G W) := by
  intro u hu x hx n
  have c : ContDiffOn ℝ ∞ (fun v => b.familyFrame s v x) (ball 0 d) :=
    fun v hv => ((tr v hv x hx).comp (f:=fun w => (w,x)) v
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  constructor
  · intro j
    have a := contDiffOn_pi.mp c j
    apply grid_frechet_bound (a.contDiffAt (isOpen_ball.mem_nhds hu))
    intro l sh len
    apply modeDelta_jet isOpen_ball a hu sh
    intro q grid ql
    exact h.local_triple isOpen_ball (convex_ball _ _) bp gp g band wp ctrl act grid
      n (ql.trans len).le j hx
  · intro i
    have a : ContDiffOn ℝ ∞ (fun v => b.positive (s v) i x) (ball 0 d) :=
      (mode_positive_operator.comp_contDiffOn c).clm_apply (ModeSlice.moment_smooth per i)
    apply grid_frechet_bound (a.contDiffAt (isOpen_ball.mem_nhds hu))
    intro l sh len
    apply modeDelta_jet isOpen_ball a hu sh
    intro q grid ql
    rw [←len,←ql]
    exact h.positive isOpen_ball (convex_ball _ _) bp gp g band wp ctrl act per size i grid hx



open scoped Matrix.Norms.Operator

/-- For the actual prescribed-period slices, all mixed differences of the error
have squared energy O(a⁴). On each compatible window the L² norms of every
relative derivative of α − H and of α − Ω are O(a²). -/
theorem prescribed_error_orders_data {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ e : ScaleParameters, ∃ d r L B J E U V : ℝ, ∃ K N Q A I O Z : ℕ → ℝ,
    0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ E ∧ 0 ≤ U ∧ 0 ≤ V ∧
    (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ N n) ∧ (∀ n, 0 ≤ Q n) ∧ (∀ n, 0 ≤ A n) ∧
    (∀ n, 0 ≤ I n) ∧ (∀ n, 0 ≤ O n) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (s : Labels → ModeSlice P R),
      MarkedScaleData e c Z p s (ball 0 d) ∧
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (4*d) ∧
      (∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).inBand (relativeFloor c) (shiftFactor c C)) ∧
      (∀ u ∈ ball (0:Labels) d,
        let v := preimageShift (R^8) p u
        v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
        (s u).M = M v ∧ (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p v ∧
        (s u).A = normalizer (R^8) (p+v) ∧ (s u).seq = correctionOrbit T v ∧
        (s u).AtPeriod (relativePeriod (R^8) p u) L) ∧
      (∀ x ∈ ball (0:Labels) d, ∀ n, ‖iteratedFDeriv ℝ n (preimageShift (R^8) p) x‖ ≤ Z n) ∧
      ErrorGridBound s (ball 0 d) I ∧
      GridOperatorBound s (ball 0 d) A ∧
      (∀ l u, ModeGrid (ball 0 d) l u → ∀ i,
        ModeEnergyBound (s u) (modeDelta l (fun x => (s x).harmonic i) u)
          (harmonicGridCost (C+d) A l.length)) ∧
      (∀ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 → z.M.atlas = P →
        (∀ u ∈ ball (0:Labels) d, z.site.active (s u).M) ∧
        z.site.smoothTriple s (ball 0 d) ∧
        ModeWindowOrders s (ball 0 d) z.site K N ∧
        ErrorWindowOrders s (ball 0 d) z.site O ∧
        ComparisonWindowOrders s (ball 0 d) z.site K N O ∧
        ModeFrameOrders s (ball 0 d) z.site Q N ∧
        z.site.jointTriple s (ball 0 d) ∧ ModeJoint s (ball 0 d) z.site) ∧
      ∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        (s u).HarmonicEstimate (s v) ‖u-v‖⁻¹ B L J E U V ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).HarmonicEstimate (s v) a B L J E U V := by
  obtain ⟨ξ,d,r,L,B,J,K,H,Z,Y,Z₃,yp,zp,dp,rp,lp,bp,jp,hp,f⟩ := prescribed_orbit_fields_data hc hC
  have mp := relativeFloor_pos hc
  obtain ⟨T₀,tp,defBd⟩ := grid_defect_bound mp (shiftFactor c C) Z₃
  obtain ⟨G,gp,g⟩ := mode_dual_control mp (shiftFactor c C)
  obtain ⟨W,wp,ctrl⟩ := ModeSite.controls_uniform mp (shiftFactor c C)
  obtain ⟨F,fp,mark⟩ := marked_projection_bound mp (shiftFactor c C) hp
    (by positivity : 0 ≤ C+d)
  obtain ⟨η,ep,small⟩ := orbit_gain_uniform K
  let I := gridErrorCost (gridRowRate Z G) (gridRowRate Y G) T₀ (C+d) L
  have ip (n) : 0 ≤ I n := gridEnergyRate_nonneg (by norm_num : (0:ℝ) ≤ 128/5) _ _ _ _
  let U := tripleRateCost B G
  let V := projectionLimit U (orbitRateCost J G) (K^2) (3*F^2)
  have up : 0 ≤ U := by unfold U tripleRateCost; positivity
  have vp : 0 ≤ V := by unfold V projectionLimit orbitRateCost cutMassLimit; positivity
  refine ⟨ξ,d,min r (min η 1),L,U,V,128/7 * (2*V + 3/2 + U*L),
    harmonicRateLimit U (C+d),cutoffRateLimit U V,
    gridHarmonicCost Z (C+d) G W,gridPositiveCost Z (C+d) G W,
    (fun n => Real.sqrt (W * gridTripleCost Z G n)),gridRowRate Z G,
    I,(fun n => Real.sqrt (W * I n)),Z₃,dp,by positivity,lp,up,vp,by positivity,
    by unfold harmonicRateLimit harmonicMassLimit; positivity,
    by unfold cutoffRateLimit cutMassLimit; positivity,
    fun _ => Real.sqrt_nonneg _,gridPositiveCost_nonneg _ _ _ _,fun _ => Real.sqrt_nonneg _,
    fun n => by unfold gridRowRate; positivity,ip,fun _ => Real.sqrt_nonneg _,?_⟩
  intro R hr p bounds
  obtain ⟨rr,re,rl⟩ : R < r ∧ R < η ∧ R < 1 := by simpa only [lt_min_iff] using hr.2
  obtain ⟨σ,M,P,T,s,nat,atlas,joint,jet,orb,sh,rate,corr,diff,cal,band,reg⟩ := f R ⟨hr.1,rr⟩ p bounds
  have per (u) (hu : u ∈ ball (0:Labels) d) :
      (s u).AtPeriod (relativePeriod (R^8) p u) L := (reg u hu).2.2.2.2.2.2.2
  have sites (y) : ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
      z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y := by
    obtain ⟨z,i,j,k,_⟩ := jet 0 (mem_ball_self dp) y
    exact ⟨z,i,j,k⟩
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    fun i => (mag_sup _).1.trans (bounds i).2
  have size (u) (hu : u ∈ ball (0:Labels) d) : ‖p+u‖ ≤ C+d :=
    (norm_add_le p u).trans (add_le_add np (mem_ball_zero_iff.mp hu).le)
  have op := jet.operator isOpen_ball (convex_ball _ _) zp gp g band
  have og := orb.orbit_grid isOpen_ball (convex_ball _ _) yp gp g band
  have de := defBd (p:=p) rl isOpen_ball (convex_ball _ _) band
    (fun x hx => (reg x hx).2.2.2.2.1) sh
  have err : ErrorGridBound s (ball 0 d) I :=
    fun _ _ h i => grid_error_mass og op de tp (fun n => by unfold gridRowRate; positivity)
      per (fun x hx => (cal x hx).2) rl.le size i h
  refine ⟨σ,M,P,T,s,nat,atlas,joint,sites,band,reg,fun x hx => (sh x hx).2,err,op,
    fun _ _ h i => grid_harmonic op per rl.le size i h,?_,?_⟩
  · have w (z : ScaleChart (relativeFloor c) (shiftFactor c C)) (hm : z.M.atlas = P) :=
      joint.window (t:=s) atlas (fun u hu => by
        obtain ⟨v,h,i,_,_,k,l,_⟩ := reg u hu
        exact ⟨v,h,i,k,l⟩) z hm
    intro z ha hm
    obtain ⟨act,sm⟩ := w z hm
    have tr := (joint.full_window (t:=s) atlas (fun u hu => by
      obtain ⟨v,h,i,_,_,k,l,_⟩ := reg u hu
      exact ⟨v,h,i,k,l⟩) z hm).2
    have h := scale_harmonic_smooth isOpen_ball mp sites band
      (fun b _ e => (w b e).2) (ModeSlice.moment_smooth per) z ha hm
    have a (u) (hu : u ∈ ball (0:Labels) d) := ctrl _ (band u hu) z ha hm
    have k := jet.window_orders isOpen_ball (convex_ball _ _) zp gp g band wp a act per rl.le size sm h
    have ew := err.window isOpen_ball wp a
    exact ⟨act,sm,k,ew,k.comparison ew isOpen_ball,jet.frame_orders zp gp g band wp a act per size tr,tr,
      tr.mode_joint act (k.first isOpen_ball rl.le (gridPositiveCost_nonneg _ _ _ _ _)) per⟩
  intro u hu v hv
  have mk := mark (band u hu) (band v hv) (cal u hu).2 (cal v hv).2 (diff u hu v hv) (size v hv)
  have h (a : ℝ) (ha : ‖a • (u-v)‖ ≤ 1) :
      (s u).HarmonicEstimate (s v) a U L V (128/7 * (2*V + 3/2 + U*L))
        (harmonicRateLimit U (C+d)) (cutoffRateLimit U V) := by
    have q := (rate.secants gp g bp (convex_ball _ _) band per hu hv ha).first
      (rate.projected_step corr gp g bp jp fp (convex_ball _ _) hu hv (band u hu)
        (cal v hv).1 (small R ⟨hr.1,re⟩) mk ha)
    refine ⟨q,?_⟩
    intro b
    obtain ⟨i,k⟩ := (per u hu).harmonic_step (per v hv) rl.le (size v hv) up q.1.1 ha b
    exact ⟨i,k,q.cut_step rl.le up vp b⟩
  refine ⟨h _ ?_,h⟩
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
  by_cases eq : ‖u-v‖ = 0
  · simp [eq]
  · rw [inv_mul_cancel₀ eq]

/-- Actual prescribed-period slices, with a covering by compatible windows
and all relative L² derivatives bounded on every such window. -/

theorem prescribed_error_orders {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B J E U V : ℝ, ∃ K N Q A I O Z : ℕ → ℝ,
    0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ E ∧ 0 ≤ U ∧ 0 ≤ V ∧
    (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ N n) ∧ (∀ n, 0 ≤ Q n) ∧ (∀ n, 0 ≤ A n) ∧
    (∀ n, 0 ≤ I n) ∧ (∀ n, 0 ≤ O n) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (s : Labels → ModeSlice P R),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (4*d) ∧
      (∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).inBand (relativeFloor c) (shiftFactor c C)) ∧
      (∀ u ∈ ball (0:Labels) d,
        let v := preimageShift (R^8) p u
        v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
        (s u).M = M v ∧ (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p v ∧
        (s u).A = normalizer (R^8) (p+v) ∧ (s u).seq = correctionOrbit T v ∧
        (s u).AtPeriod (relativePeriod (R^8) p u) L) ∧
      (∀ x ∈ ball (0:Labels) d, ∀ n, ‖iteratedFDeriv ℝ n (preimageShift (R^8) p) x‖ ≤ Z n) ∧
      ErrorGridBound s (ball 0 d) I ∧
      GridOperatorBound s (ball 0 d) A ∧
      (∀ l u, ModeGrid (ball 0 d) l u → ∀ i,
        ModeEnergyBound (s u) (modeDelta l (fun x => (s x).harmonic i) u)
          (harmonicGridCost (C+d) A l.length)) ∧
      (∀ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 → z.M.atlas = P →
        (∀ u ∈ ball (0:Labels) d, z.site.active (s u).M) ∧
        z.site.smoothTriple s (ball 0 d) ∧
        ModeWindowOrders s (ball 0 d) z.site K N ∧
        ErrorWindowOrders s (ball 0 d) z.site O ∧
        ComparisonWindowOrders s (ball 0 d) z.site K N O ∧
        ModeFrameOrders s (ball 0 d) z.site Q N ∧
        z.site.jointTriple s (ball 0 d) ∧ ModeJoint s (ball 0 d) z.site) ∧
      ∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        (s u).HarmonicEstimate (s v) ‖u-v‖⁻¹ B L J E U V ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).HarmonicEstimate (s v) a B L J E U V := by
  obtain ⟨_,d,r,L,B,J,E,U,V,K,N,Q,A,I,O,Z,dp,rp,lp,bp,jp,ep,up,vp,k,n,q,a,i,o,f⟩ :=
    prescribed_error_orders_data hc hC
  refine ⟨d,r,L,B,J,E,U,V,K,N,Q,A,I,O,Z,dp,rp,lp,bp,jp,ep,up,vp,k,n,q,a,i,o,?_⟩
  intro R hr p band
  obtain ⟨σ,M,P,T,s,_,h⟩ := f R hr p band
  exact ⟨σ,M,P,T,s,h⟩

theorem prescribed_mode_orders {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B J E U V : ℝ, ∃ K N Q A : ℕ → ℝ,
    0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ E ∧ 0 ≤ U ∧ 0 ≤ V ∧
    (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ N n) ∧ (∀ n, 0 ≤ Q n) ∧ (∀ n, 0 ≤ A n) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (σ : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale)
      (T : CorrectionMap) (s : Labels → ModeSlice P R),
      (∀ u, (M u).atlas = P) ∧
      JointSmoothFamily M (fun v => normalizer (R^8) (p+v)) T (4*d) ∧
      (∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y) ∧
      (∀ u ∈ ball (0:Labels) d, (s u).inBand (relativeFloor c) (shiftFactor c C)) ∧
      (∀ u ∈ ball (0:Labels) d,
        let v := preimageShift (R^8) p u
        v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
        (s u).M = M v ∧ (s u).σ = σ ∧ (s u).p = relativePeriod (R^8) p v ∧
        (s u).A = normalizer (R^8) (p+v) ∧ (s u).seq = correctionOrbit T v ∧
        (s u).AtPeriod (relativePeriod (R^8) p u) L) ∧
      GridOperatorBound s (ball 0 d) A ∧
      (∀ l u, ModeGrid (ball 0 d) l u → ∀ i,
        ModeEnergyBound (s u) (modeDelta l (fun x => (s x).harmonic i) u)
          (harmonicGridCost (C+d) A l.length)) ∧
      (∀ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 → z.M.atlas = P →
        (∀ u ∈ ball (0:Labels) d, z.site.active (s u).M) ∧
        z.site.smoothTriple s (ball 0 d) ∧
        ModeWindowOrders s (ball 0 d) z.site K N ∧
        ModeFrameOrders s (ball 0 d) z.site Q N ∧
        z.site.jointTriple s (ball 0 d) ∧ ModeJoint s (ball 0 d) z.site) ∧
      ∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        (s u).HarmonicEstimate (s v) ‖u-v‖⁻¹ B L J E U V ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).HarmonicEstimate (s v) a B L J E U V := by
  obtain ⟨d,r,L,B,J,E,U,V,K,N,Q,A,_,_,_,dp,rp,lp,bp,jp,ep,up,vp,kp,np,qp,ap,_,_,f⟩ :=
    prescribed_error_orders hc hC
  refine ⟨d,r,L,B,J,E,U,V,K,N,Q,A,dp,rp,lp,bp,jp,ep,up,vp,kp,np,qp,ap,?_⟩
  intro R hr p bounds
  obtain ⟨σ,M,P,T,s,atlas,joint,sites,band,reg,_,_,op,h,windows,sec⟩ := f R hr p bounds
  refine ⟨σ,M,P,T,s,atlas,joint,sites,band,reg,op,h,?_,sec⟩
  intro z ha hm
  obtain ⟨act,sm,k,_,_,t⟩ := windows z ha hm
  exact ⟨act,sm,k,t⟩

end Ricci5.Kummer.Forms.IndependentMarking
