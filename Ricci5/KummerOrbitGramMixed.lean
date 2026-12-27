import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitShellMixed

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


open PoleFrame

theorem gramLabel_model {c C R H J δ : ℝ} (hc : 0 < c) (rp : 0 < R)
    {p u : Labels} {v : List Labels} (vn : v ≠ []) {s : Tip → Bool}
    {M : Labels → IndependentMarking} (b : Tip) (i : Fin 3)
    (info : ∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s ∧
      magnitude ((p+w) b) ∈ Icc c C ∧ Regular (-((R^8)^4),p+w))
    (Y : C2 → Resolved) (z : C2 → ℝ) {x : C2}
    (model : ∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u, (M w).wedgeDensity (Y y) =
      (1:Mat) + R^28 • shellMatrix ((p+w) b) (z y))
    (g : Labels → Period) (eg : ∀ w, g w = gramOuter (gramPath R p b 0 w) i)
    (bg : R^32 * ‖labelJet v g u‖ ≤ H*δ)
    (l : List C2)
    (F : C2 → Period)
    (ef : F = fieldLabel (fun w y => gramInner (gramPath R p b (z y) w) i) u v)
    (sm : ContDiffAt ℝ ∞ F x) (bf : R^28 * ‖jetList l F x‖ ≤ J*δ) :
    let G := fun y => gramLabelJet M (fun w => normalizer (R^8) (p+w)) v u (Y y) i
    ContDiffAt ℝ ∞ G x ∧ ‖jetList l G x‖ ≤ (H+J)*δ := by
  intro G
  let V : C2 → Period := fun _ => R^32 • labelJet v g u
  let L := R^28 • ContinuousLinearMap.id ℝ Period
  have e : G =ᶠ[𝓝 x] V + L ∘ F := by
    filter_upwards [model] with y hy
    let f := fun w => gramInner (gramPath R p b (z y) w) i
    have eq : (fun w => (M w).axisGram (normalizer (R^8) (p+w)) (Y y) i) =ᶠ[𝓝 u]
        fun w => (1:Mat) i + R^32 • g w + R^28 • f w := by
      filter_upwards [hy,info] with w hw h
      rw [eg]
      exact gram_profiles_eq h.1 hw h.2.2 i
    have path (t) : ContDiff ℝ ∞ (gramPath R p b t) := by
      rw [gramPath_affine]
      exact contDiff_const.add (gramSlope b).contDiff
    have sg : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ g w := by
      rw [funext eg]
      filter_upwards [info] with w hw
      have k := gram_profiles_smooth (x:=gramPath R p b 0 w) hw.2.2 (hc.trans_le hw.2.1.1)
      exact (contDiffAt_pi.mp k.1 i).comp w (path 0).contDiffAt
    have sf : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ f w := by
      filter_upwards [info] with w hw
      have k := gram_profiles_smooth (x:=gramPath R p b (z y) w) hw.2.2 (hc.trans_le hw.2.1.1)
      exact (contDiffAt_pi.mp k.2 i).comp w (path _).contDiffAt
    rw [ef]
    exact labelJet_model vn eq sg sf
  have a : ContDiffAt ℝ ∞ V x := contDiffAt_const
  have t := L.contDiff.contDiffAt.comp x sm (n:=∞)
  refine ⟨(a.add t).congr_of_eventuallyEq e,?_⟩
  rw [(jet_germ l e).self_of_nhds,jet_add l a t,jet_linear l L sm,add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · by_cases ne : l = []
    · subst l
      simp only [jetList,V,norm_smul,Real.norm_of_nonneg (pow_nonneg rp.le 32)]
      exact bg
    rw [show V = (fun _ => R^32 • labelJet v g u) from rfl,constant_jet ne]
    exact (show ‖(0:C2 → Period) x‖ ≤ R^32 * ‖labelJet v g u‖ by simp;positivity).trans bg
  · simpa only [L,_root_.smul_apply,ContinuousLinearMap.id_apply,norm_smul,
      Real.norm_of_nonneg (pow_nonneg rp.le 28)] using bf

attribute [local instance] ScaleChart.inst

theorem scale_gram_mixed {c d D : ℝ} (hc : 0 < c) (hd : 0 < D) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ R ∈ Ioo (0:ℝ) ε,
    ∀ (M : Labels → IndependentMarking) (P : BackgroundScale) (s : Tip → Bool)
      (p u : Labels), (∀ w, (M w).atlas = P) →
      (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s ∧
        ∀ b, magnitude ((p+w) b) ∈ Icc c C) →
      ∀ v, ShortLabels v → v.length = m → v ≠ [] → ∀ a : ScaleChart d D, a.M = M u → a.a = R^8 → a.small →
      ∀ i, ∀ x ∈ closedBall (0:C2) 2, ∀ l, Short l → l.length ≤ n →
      let G := fun y => gramLabelJet M (fun w => normalizer (R^8) (p+w)) v u (a.site.point y) i
      ContDiffAt ℝ ∞ G x ∧ ‖jetList l G x‖ ≤ K*a.weight := by
  obtain ⟨r,rp,reg⟩ := uniform_neighborhood C
  have ok (x : GramInput) (hx : x ∈ gramCompact r c C) :=
    reg _ (abs_le.mpr hx.1.1) _ (mem_closedBall_zero_iff.mp hx.1.2)
  have sm (x : GramInput) (hx : x ∈ gramCompact r c C) :=
    gram_profiles_smooth (x:=x) (ok x hx) (hc.trans_le hx.2.1.1)
  obtain ⟨e,ep,inner⟩ := innerLabel_weighted hc hd C
  obtain ⟨H,hp,outer⟩ := gram_outer_power
  refine ⟨min (min r e) 1,lt_min (lt_min rp ep) one_pos,?_⟩
  intro m n
  obtain ⟨B,bp,bd⟩ := gramCompact_bound (fun x hx => (sm x hx).1) m
  obtain ⟨J,jp,est⟩ := inner m n
  refine ⟨B*H+J,by positivity,?_⟩
  intro R hr M P s p u atlas info v hv vm vn a em ea small i x hx l ls len
  have ru := (lt_min_iff.mp hr.2).2.le
  have rt : |-((R^8)^4)| ≤ min r e := by
    rw [abs_neg,abs_of_nonneg (by exact pow_nonneg (pow_nonneg hr.1.le 8) 4 : 0 ≤ (R^8)^4),←pow_mul]
    exact (pow_le_of_le_one hr.1.le ru (by decide)).trans (lt_min_iff.mp hr.2).1.le
  have norm (b : Tip) (w : Labels) (hw : ∀ j, magnitude ((p+w) j) ∈ Icc c C) :
      ‖p+w‖ ≤ C := (pi_norm_le_iff_of_nonneg (hc.le.trans (hw b).1 |>.trans (hw b).2)).mpr
        (fun j => (mag_sup _).1.trans (hw j).2)
  have spec (b : Tip) (w : Labels) (hw : ∀ j, magnitude ((p+w) j) ∈ Icc c C) :
      gramPath R p b 0 w ∈ gramCompact r c C :=
    ⟨⟨abs_le.mp (rt.trans (min_le_left _ _)),mem_closedBall_zero_iff.mpr (norm b w hw)⟩,
      hw b,le_rfl,mul_nonneg (by norm_num) (Real.sqrt_nonneg _)⟩
  have hi (b : Tip) := info.mono fun w hw => And.intro hw.1
    (And.intro (hw.2 b) (ok _ (spec b w hw.2)))
  have path (b : Tip) := bd R p b 0 u (info.mono fun w hw => spec b w hw.2) i v hv vm
  have bg (b : Tip) (y : Resolved) :
      R^32 * ‖labelJet v (fun w => gramOuter (gramPath R p b 0 w) i) u‖ ≤
      B*H*(errorSize (R^8)/physicalWeight (R^8) y) := by
    rw [mul_comm,mul_assoc B]
    exact mul_le_mul (path b) (outer R ⟨hr.1,ru⟩ y) (pow_nonneg hr.1.le _) bp
  rcases a with ⟨N,q,s',A,h,det,hn,a,ha,strip,y,k,inst,o,r',t,eq,rp',tp,dom,geom⟩
  change N = M u at em
  change a = R^8 at ea
  subst N a
  obtain ⟨ac,ad⟩ : R^8 ≤ coreRadius ∧ R^8 ≤ d := small
  let Y := fun z => k.chart.symm (zoom o r' t z)
  change ContDiffAt ℝ ∞ (fun z => gramLabelJet M _ v u (Y z) i) x ∧
    ‖jetList l (fun z => gramLabelJet M _ v u (Y z) i) x‖ ≤
      (B*H+J)*(errorSize (R^8)/physicalWeight (R^8) y)
  have near := ((M u).zoomDomain_open k o r' t).mem_nhds (dom hx)
  cases k with
  | window w =>
    let b := index (.window w)
    apply gramLabel_model hc hr.1 vn b i (hi b) Y (fun _ => 0) _ _ (fun _ => rfl)
      (bg b y) l (0:C2 → Period) _ contDiffAt_const
    · rw [jet_zero,Pi.zero_apply,norm_zero,mul_zero]
      exact mul_nonneg jp (div_pos (Real.rpow_pos_of_pos ha _) (physicalWeight_pos ha _)).le
    · filter_upwards [near] with z hz
      filter_upwards [info] with w' hw
      obtain ⟨j,hj⟩ := (M w').density_model hw.1 (Y z)
      have act : Y z ∈ (ChartIndex.window w).active (M w').atlas.S := by
        rw [atlas,←atlas u]
        exact hz.2
      rw [(M w').tip j |>.scale.relativeDensity_exterior ((M w').active _ j act),raw_one] at hj
      rw [hj,shellMatrix_zero,smul_zero,add_zero]
    · funext z
      unfold fieldLabel
      have zero : (fun w => gramInner (gramPath R p b 0 w) i) = fun _ => (0:Period) := by
        funext w j
        simp [gramInner,gramPath,shellMatrix_zero]
      simp only [zero,labelJet_constant vn]
      rfl
  | cap b side =>
    obtain ⟨_,ho,hs,rr,tt⟩ := geom
    let Q : affineDomain := ⟨o,hs.trans core_three_quarters⟩
    have yz : chartParam b side Q = y :=
      ((ChartIndex.cap b side).chart_symm_param Q).symm.trans eq
    have sh : (R^8)^2 ≤ ((M u).tip b).scale.S := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) ((M u).tip b).scale.hS.le
      rw [(h b).2.2.1,←pow_mul]
      have au : R^8 ≤ 1 := ac.trans core_le_one
      exact (pow_le_pow_of_le_one ha.le au (by decide : 2 ≤ 2*4)).trans
        (by rw [sq];exact (mul_le_mul_of_nonneg_right ad ha.le).trans (strip b).1)
    have ub := (cap_radius_bounds ha b side Q).2.2
    rw [yz] at ub
    have ht : r' ∈ Ioc (0:ℝ) (1/64) := ⟨rp',rr.le⟩
    have te : t = r' * radiusAt (R^8) y ^ 2 := by rw [rr,tt]
    have hq := info.self_of_nhds
    have jet := est hr.1 (rt.trans (min_le_right _ _)) p u v b i (norm b u hq.2) (hq.2 b)
      hv vm _ ((M u).ratios hr.1 hq.1 b).2 (h b).2.2.1 (strip b).2 sh o y ho ub r' ht x hx
    dsimp only at jet
    rw [←te] at jet
    refine gramLabel_model hc hr.1 vn b i (hi b) Y
      (fun z => radiusSq (zoom o r' t z) / R^2) ?_ _ (fun _ => rfl)
      (bg b y) l _ rfl jet.1 (jet.2 l ls len)
    filter_upwards [near] with z hz
    filter_upwards [info] with w hw
    let k := ChartIndex.cap b side
    let a : affineDomain := ⟨zoom o r' t z,show zoom o r' t z ∈ k.domain from k.chart_target ▸ hz.1⟩
    have ey : Y z = chartParam b side a := k.chart_symm_param a
    rw [ey,(M w).cap_wedge_formula hw.1 b side a,capD,((M w).ratios hr.1 hw.1 b).1,
      ((M w).ratios hr.1 hw.1 b).2]
    have m := shellMatrix_scale hr.1 (hc.trans_le (hw.2 b).1) (radiusSq a.val / R^2)
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hr.1.ne')] at m
    exact m


end Ricci5.Kummer.Forms.IndependentMarking
