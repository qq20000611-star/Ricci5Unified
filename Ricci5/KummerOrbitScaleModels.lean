import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitScaleInterior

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
local instance instScaleModelsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def CapFrameOrder (n : ℕ) (M : IndependentMarking) (a G θ : ℝ) : Prop :=
  ∀ (b : Tip) (s : Bool) (q : affineDomain), ‖q.val.1‖ ≤ 1 →
    radiusSq q.val < (3*coreRadius/4)^2 →
    let t := θ * radiusAt a (chartParam b s q)^2
    ∀ x ∈ closedBall (0:C2) 2, ∀ l : List C2, Short l → l.length ≤ n →
      ‖jetList l (M.scaledFrame (.cap b s) q.val θ t) x‖ ≤ G

def AwayFrameOrder (n : ℕ) (M : IndependentMarking) (a G θ η : ℝ) : Prop :=
  ∀ (b : Tip) (s : Bool) (p : affineDomain), ‖p.val.1‖ ≤ 1 →
    radiusSq p.val < (3*coreRadius/4)^2 →
    let r := radiusAt a (chartParam b s p)
    ∀ x ∈ closedBall (0:C2) 2, η ≤ ‖(zoom (frameCenter p.val r) θ θ x).2‖ →
    ∀ l : List C2, Short l → l.length ≤ n →
      ‖jetList l (M.scaledFrame (.cap b s) p.val θ (θ*r^2)) x‖ ≤ G

theorem cap_frame_order_step (n : ℕ) {d : ℝ} (hd : 0 < d) (D : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (M : IndependentMarking) {a θ Z : ℝ}, 0 < a →
    θ ∈ Ioc (0:ℝ) (1/64) → (∀ b, (M.tip b).scale.a ∈ Icc (d*a) (D*a)) →
    M.AwayFrameOrder n a Z θ (boltWidth d) → M.CapFrameOrder n a (max G Z) θ := by
  obtain ⟨G,hg,bd⟩ := bolt_frame_jets (max (8/d) D) n
  refine ⟨G,hg,?_⟩
  intro M a θ Z ha ht strip away b s p hs hp t x hx l hl len
  let r := radiusAt a (chartParam b s p)
  let z := zoom (frameCenter p.val r) θ θ x
  rcases lt_or_ge ‖z.2‖ (boltWidth d) with small|far
  · have mem : (a/r,z) ∈ frameRegion := frameRegion_mem ha b s p hs ht hx
    have ar : a ≤ r := radius_lower ha _
    obtain ⟨lo,hi,inside⟩ := bolt_region ha ar hd (strip b).1 (strip b).2 mem small
    exact (bd M b s p.val (ha.trans_le ar) ht lo hi x (mem_closedBall_zero_iff.mp mem.1.2)
      inside l hl len).trans (le_max_left _ _)
  exact (away b s p hs hp x hx far l hl len).trans (le_max_right _ _)

theorem away_frame_order (n : ℕ) {η : ℝ} (hp : 0 < η) (D : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (M : IndependentMarking) {a θ : ℝ}, 0 < a →
    θ ∈ Ioc (0:ℝ) (1/64) → (∀ b, (M.tip b).scale.a ≤ D*a) →
    M.AwayFrameOrder n a G θ η := by
  obtain ⟨G₀,p₀,h₀⟩ := link_frame_jets hp D n false
  obtain ⟨G₁,_,h₁⟩ := link_frame_jets hp D n true
  refine ⟨max G₀ G₁,le_max_of_le_left p₀,?_⟩
  intro M a θ ha ht upper b s p hs _ r x hx sep l short len
  have ar : a ≤ r := radius_lower ha _
  have rp := ha.trans_le ar
  have dp := pos_of_mul_pos_left ((M.tip b).scale.ha.trans_le (upper b)) ha.le
  have hi : (M.tip b).scale.a/r ≤ D :=
    (div_le_iff₀ rp).mpr ((upper b).trans (mul_le_mul_of_nonneg_left ar dp.le))
  have hz := mem_closedBall_zero_iff.mp (frameRegion_mem ha b s p hs ht hx).1.2
  cases s
  · exact (h₀ M b p.val rp ht hi x hz sep l short len).trans (le_max_left _ _)
  · exact (h₁ M b p.val rp ht hi x hz sep l short len).trans (le_max_right _ _)

theorem uniform_cap_order (n : ℕ) {d : ℝ} (hd : 0 < d) (D : ℝ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (M : IndependentMarking) {a θ : ℝ}, 0 < a →
    θ ∈ Ioc (0:ℝ) (1/64) → (∀ b, (M.tip b).scale.a ∈ Icc (d*a) (D*a)) →
    M.CapFrameOrder n a Z θ := by
  obtain ⟨G,gp,reduce⟩ := cap_frame_order_step n hd D
  obtain ⟨L,_,away⟩ := away_frame_order n (boltWidth_pos hd) D
  exact ⟨max G L,le_max_of_le_left gp,fun M _ _ ha ht strip =>
    reduce M ha ht strip (away M ha ht (fun b => (strip b).2))⟩

def SourceOrder (n : ℕ) (F : Fin 3 → C2 → Period) (D : ℝ) : Prop :=
  ∀ j x, x ∈ closedBall (0:C2) 2 → ContDiffAt ℝ ∞ (F j) x ∧
    ∀ l : List C2, Short l → l ≠ [] → l.length ≤ n → ‖jetList l (F j) x‖^2 ≤ D

theorem shell_source_order (n : ℕ) {D : ℝ} (hd : 0 < D) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
    M.Realizes p s → M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {a : ℝ}, a ∈ Ioc (0:ℝ) coreRadius →
    ∀ (b : Tip) (u : Bool) [Nonempty (ChartIndex.cap b u).domain] (q : affineDomain),
    (M.tip b).scale.a ≤ D*a → a^2 ≤ (M.tip b).scale.S →
    radiusSq q.val < (3*coreRadius/4)^2 → ‖q.val.1‖ ≤ 1 → ∀ θ ∈ Ioc (0:ℝ) (1/64),
    let y := chartParam b u q
    SourceOrder n (M.zoomSeed (.cap b u) q.val θ (θ*radiusAt a y^2) A) (W*localError a y) := by
  obtain ⟨J,jp,bd⟩ := compact_zoom_jets (isCompact_closedBall (0:C2) 2)
    (show (0:ℝ) ≤ 1 from zero_le_one) n shellProfile_smooth
  refine ⟨shellCost D J,by unfold shellCost;positivity,?_⟩
  intro M p s h det A hn a ha b u inst q le hs sq slope θ ht y j x hx
  let P := (M.tip b).scale
  let t := θ * radiusAt a y^2
  have eq : P.S^4 = P.a := (h b).2.2.1
  obtain ⟨sm,jet⟩ := M.cap_seed_jet h det hn b u q.val θ t j
    ((M.cap_zoom_active ha b u q sq slope ht).1 hx)
  refine ⟨sm,?_⟩
  intro l ls ne len
  refine (pow_le_pow_left₀ (norm_nonneg _) (jet l ne) 2).trans ?_
  by_cases shell : radiusSq (zoom q.val θ t x) ∈ Icc P.S (2*P.S)
  · obtain ⟨rr,td,xm⟩ := shell_chart_location P q.val hs slope
      (cap_radius_bounds ha.1 b u q).2.2 ht hx shell.2
    have ht1 : |θ| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.trans (by norm_num)
    have z := bd _ ht1 td x xm l ls len
    change (2*‖jetList l (capRadial P q.val θ t) x‖)^2 ≤ _
    rw [cap_radial_profile P eq,jet_linear l _
      (shellProfile_smooth.comp (zoom_smooth _ _ _)).contDiffAt]
    refine le_trans ?_ (shell_power (J:=J) ha.1 hd P eq le y rr)
    apply pow_le_pow_left₀ (by positivity) _ 2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have sp := P.hS
    simp only [_root_.smul_apply,ContinuousLinearMap.id_apply,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (pow_pos sp 14).le]
    exact mul_le_mul_of_nonneg_left z (by positivity)
  · rw [cap_radial_off P q.val θ t shell l,norm_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (by unfold shellCost;positivity) (localError_size ha.1 y).1


structure ScaleChart (d D : ℝ) where
  M : IndependentMarking
  p : Labels
  s : Tip → Bool
  A : Mat
  h : M.Realizes p s
  det : M.densityClose
  hn : A * intersection p * Aᵀ = 1
  a : ℝ
  ha : 0 < a
  strip : ∀ b, (M.tip b).scale.a ∈ Icc (d*a) (D*a)
  y : Resolved
  i : ChartIndex
  inst : Nonempty i.domain
  o : C2
  r : ℝ
  t : ℝ
  eq : i.chart.symm o = y
  rp : 0 < r
  tp : 0 < t
  dom : closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t
  geom : match i with
    | .cap _ _ => y ∈ capZone ∧ ‖o.1‖ ≤ 1 ∧ radiusSq o < (3*coreRadius/4)^2 ∧
        r = 1/64 ∧ t = 1/64 * radiusAt a y^2
    | .window _ => y ∉ capZone ∧ t = r

variable {d D : ℝ}

def ScaleChart.model (b : ScaleChart d D) := b.M.approximateTriple b.A b.i b.o b.r b.t

theorem ScaleChart.model_bounds (hd : 0 < d) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ScaleChart d D, ∀ x ∈ modeBall,
      ∀ l, Short l → l.length ≤ n → ‖jetList l b.model x‖ ≤ K := by
  obtain ⟨F,fp,win⟩ := flat_jets_size
  obtain ⟨G,gp,cap⟩ := uniform_cap_order n hd D
  refine ⟨6*max G F,by positivity,?_⟩
  rintro ⟨M,p,s,A,h,det,hn,a,ha,strip,y,i,inst,o,r,t,eq,rp,tp,dom,geom⟩ x hx l sh len
  change ‖jetList l (M.approximateTriple A i o r t) x‖ ≤ _
  have act : M.approximateTriple A i o r t = matrixAct A ∘ M.scaledFrame i o r t := by
    funext z j
    rw [approximateTriple,axis,←M.plane_value]
    simp only [markedPlane,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
    rfl
  rw [act,jet_linear l _ (M.scaledFrame_smooth i o r t x)]
  apply M.matrixAct_norm h det hn
  cases i with
  | window w =>
    obtain ⟨_,tr⟩ := geom
    subst t
    exact (win M w o rp x l).trans (le_max_right _ _)
  | cap b side =>
    obtain ⟨_,ho,hs,rr,tt⟩ := geom
    let z : affineDomain := ⟨o,hs.trans core_three_quarters⟩
    have yz : chartParam b side z = y :=
      ((ChartIndex.cap b side).chart_symm_param z).symm.trans eq
    have hx' := closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)
    have k := cap M ha (θ:=1/64) ⟨by norm_num,le_rfl⟩ strip b side z ho hs x hx' l sh len
    rw [yz] at k
    rw [rr,tt]
    exact k.trans (le_max_left _ _)

theorem ScaleChart.model_uniform (hd : 0 < d) (n : ℕ) :
    UniformJetSup (ScaleChart.model (d:=d) (D:=D)) n := by
  obtain ⟨K,_,bd⟩ := ScaleChart.model_bounds (D:=D) hd n
  intro r hr
  exact ⟨K^2,sq_nonneg _,fun b l sh hl x hx => pow_le_pow_left₀ (norm_nonneg _)
    (bd b x (closedBall_subset_ball hr.2 hx) l sh hl) 2⟩

end Ricci5.Kummer.Forms.IndependentMarking
