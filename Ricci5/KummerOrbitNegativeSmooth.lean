import Ricci5.KummerOrbitHarmonicSmooth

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
local instance instNegativeSmoothTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} {t : Labels → ModeSlice P R}
    {S : Set Labels} {b : ModeSite}

def ModeSlice.negative (s : ModeSlice P R) (a : Tip) := s.M.inAtlas (s.Q a)

theorem ModeSite.read_split (s : ModeSlice P R) (act : b.active s.M)
    (a : Tip) {x : C2} (hx : x ∈ modeBall) :
    b.read s.M (s.harmonic a) x = b.read s.M (s.negative a) x +
      tripleMap (b.triple s.M s.A s.seq x) (s.M.seedMoment s.A s.seq a) := by
  let L := s.M.zoomPull b.i b.o b.r b.t x
  let y := b.point x
  have k (j) : L (s.M.limitTriple s.A s.seq (s.M.atlas.frame y) j) =
      b.triple s.M s.A s.seq x j := s.sol.zoom_fundamental (act hx) j
  change L (s.M.inAtlas (s.F a) y) = L (s.M.inAtlas (s.Q a) y) + _
  rw [s.data.actual_split s.sol,map_add]
  simp only [tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,k]

theorem mode_positive_operator :
    ContDiff ℝ ∞ (fun W : ChartTriple => (tripleMap W).toContinuousLinearMap) := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  change ContDiff ℝ ∞ (fun W : ChartTriple => v 0 • W 0 + v 1 • W 1 + v 2 • W 2)
  fun_prop

def SmoothNegativeWindow (t : Labels → ModeSlice P R) (S : Set Labels) (w : ModeSite) : Prop :=
  ∀ a : Tip, ∃ X : Labels → w.formsL2, ContDiffOn ℝ ∞ X S ∧
    ∀ u ∈ S, w.stores (t u).M ((t u).negative a) (X u)

theorem SmoothHarmonicWindow.negative (h : SmoothHarmonicWindow t S b)
    (op : IsOpen S) (act : ∀ u ∈ S, b.active (t u).M) (reg : b.smoothTriple t S)
    (mom : ∀ a, ContDiffOn ℝ ∞ (fun u => (t u).M.seedMoment (t u).A (t u).seq a) S) :
    SmoothNegativeWindow t S b := by
  obtain ⟨w,hw,e⟩ := b.window_coord
  let f := fun z : Labels × C2 =>
    (tripleMap (b.triple (t z.1).M (t z.1).A (t z.1).seq z.2)).toContinuousLinearMap
  have c : ∀ u ∈ S, ∀ x ∈ modeDisk, ContDiffAt ℝ ∞ f (u,x) :=
    fun u hu x hx => mode_positive_operator.contDiffAt.comp _ (reg u hu x hx)
  obtain ⟨B,cb,k⟩ := mode_multiply_smooth op hw c
  intro a
  obtain ⟨X,cx,r⟩ := h a
  let g := fun u => Lp.const 2 b.windowMeasure ((t u).M.seedMoment (t u).A (t u).seq a)
  have cg : ContDiffOn ℝ ∞ g S :=
    (Lp.constL (E:=Period) 2 b.windowMeasure ℝ).contDiff.comp_contDiffOn (mom a)
  refine ⟨fun u => X u - B u (g u),cx.sub (cb.clm_apply cg),?_⟩
  intro u hu
  filter_upwards [Lp.coeFn_sub (X u) (B u (g u)),r u,k u hu (g u),
    Lp.coeFn_const 2 b.windowMeasure ((t u).M.seedMoment (t u).A (t u).seq a),
    ae_restrict_mem b.open_window.measurableSet] with y sub hy hB hg my
  have ge : g u y = (t u).M.seedMoment (t u).A (t u).seq a := hg
  rw [sub,Pi.sub_apply,hy,hB,e y my,ge,ModeSite.read_split _ (act u hu) a (b.window_region my).2]
  exact add_sub_cancel_right _ _


variable {m D d L : ℝ} {M : Labels → IndependentMarking} {p : Labels}
    {T : CorrectionMap}

theorem ModeSlice.moment_smooth
    (per : ∀ u ∈ S, (t u).AtPeriod (relativePeriod (R^8) p u) L) (a : Tip) :
    ContDiffOn ℝ ∞ (fun u => (t u).M.seedMoment (t u).A (t u).seq a) S := by
  apply contDiffOn_pi.mpr
  intro j
  have h := contDiff_pi.mp (contDiff_pi.mp (relativePeriod_smooth (R^8) p) a) j
  exact ((h.neg.div_const 2).of_le (show ∞ ≤ (⊤ : WithTop ℕ∞) by simp)).contDiffOn.congr fun u hu => (per u hu).2.2.2.2.1.moments a j

attribute [local instance] ScaleChart.inst

def ModeSite.jointTriple (b : ModeSite) (t : Labels → ModeSlice P R) (S : Set Labels) : Prop :=
  ∀ u ∈ S, ∀ x ∈ modeBall, ContDiffAt ℝ ∞
    (fun z : Labels × C2 => b.triple (t z.1).M (t z.1).A (t z.1).seq z.2) (u,x)

theorem JointSmoothFamily.full_window (joint : JointSmoothFamily M
    (fun v => normalizer (R^8) (p+v)) T (4*d)) (atlas : ∀ v, (M v).atlas = P)
    (chart : ∀ u ∈ ball (0:Labels) d,
      let v := preimageShift (R^8) p u
      v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
      (t u).M = M v ∧ (t u).A = normalizer (R^8) (p+v) ∧ (t u).seq = correctionOrbit T v)
    (z : ScaleChart m D) (hm : z.M.atlas = P) :
    (∀ u ∈ ball (0:Labels) d, z.site.active (t u).M) ∧ z.site.jointTriple t (ball 0 d) := by
  have act (N : IndependentMarking) (hn : N.atlas = P) : z.site.active N := by
    have h := z.active
    unfold ModeSite.active zoomDomain activeChart at h ⊢
    rwa [hn,←hm]
  refine ⟨fun u _ => act _ (t u).atlas,?_⟩
  intro u hu x hx
  let φ := preimageShift (R^8) p
  let g := fun w : Labels × C2 => (φ w.1,w.2)
  let f := fun w : Labels × C2 => z.site.triple (M w.1)
    (normalizer (R^8) (p+w.1)) (correctionOrbit T w.1) w.2
  have dg : ContDiffAt ℝ ∞ g (u,x) :=
    (((chart u hu).2.1).of_le (by simp) |>.comp (u,x) contDiffAt_fst).prodMk contDiffAt_snd
  have reg : ContDiffOn ℝ ∞ f (spatialDomain (4*d/2)) :=
    (joint z.site (fun v _ => act _ (atlas v))).2.1
  have m : g (u,x) ∈ spatialDomain (4*d/2) := by
    rw [show 4*d/2 = 2*d by ring]
    exact ⟨(chart u hu).1,hx⟩
  apply ((reg.contDiffAt ((spatialDomain_open _).mem_nhds m)).comp (u,x) dg).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds hu)] with w hw
  obtain ⟨_,_,e,h,k⟩ := chart w.1 hw
  rw [e,h,k]
  rfl


theorem JointSmoothFamily.window (joint : JointSmoothFamily M
    (fun v => normalizer (R^8) (p+v)) T (4*d)) (atlas : ∀ v, (M v).atlas = P)
    (chart : ∀ u ∈ ball (0:Labels) d,
      let v := preimageShift (R^8) p u
      v ∈ ball (0:Labels) (2*d) ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift (R^8) p) u ∧
      (t u).M = M v ∧ (t u).A = normalizer (R^8) (p+v) ∧ (t u).seq = correctionOrbit T v)
    (z : ScaleChart m D) (hm : z.M.atlas = P) :
    (∀ u ∈ ball (0:Labels) d, z.site.active (t u).M) ∧ z.site.smoothTriple t (ball 0 d) := by
  obtain ⟨act,reg⟩ := joint.full_window atlas chart z hm
  exact ⟨act,fun u hu x hx => reg u hu x (modeDisk_sub hx)⟩

open scoped Matrix.Norms.Operator

/-- For each fixed scale, both the full harmonic representative and its
anti-self-dual part vary smoothly in L² on every compatible scale window.
The same family enjoys the uniform first relative secant estimates. -/
theorem prescribed_harmonic_smooth {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B J E U V : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ E ∧ 0 ≤ U ∧ 0 ≤ V ∧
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
      (∀ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 → z.M.atlas = P →
        (∀ u ∈ ball (0:Labels) d, z.site.active (s u).M) ∧
        z.site.smoothTriple s (ball 0 d) ∧
        SmoothHarmonicWindow s (ball 0 d) z.site ∧ SmoothNegativeWindow s (ball 0 d) z.site) ∧
      ∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        (s u).HarmonicEstimate (s v) ‖u-v‖⁻¹ B L J E U V ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).HarmonicEstimate (s v) a B L J E U V := by
  obtain ⟨d,r,L,B,J,E,U,V,dp,rp,lp,bp,jp,ep,up,vp,f⟩ :=
    prescribed_harmonic_secants_cover hc hC
  refine ⟨d,r,L,B,J,E,U,V,dp,rp,lp,bp,jp,ep,up,vp,?_⟩
  intro R hr p bounds
  obtain ⟨σ,M,P,T,s,atlas,joint,sites,band,reg,est⟩ := f R hr p bounds
  refine ⟨σ,M,P,T,s,atlas,joint,sites,band,reg,?_,est⟩
  have per (u) (hu : u ∈ ball (0:Labels) d) :
      (s u).AtPeriod (relativePeriod (R^8) p u) L := (reg u hu).2.2.2.2.2.2.2
  have mom := ModeSlice.moment_smooth per
  have w (z : ScaleChart (relativeFloor c) (shiftFactor c C)) (hm : z.M.atlas = P) :=
    joint.window (t:=s) atlas (fun u hu => by
      obtain ⟨v,h,i,_,_,k,l,_⟩ := reg u hu
      exact ⟨v,h,i,k,l⟩) z hm
  intro z ha hm
  have h := scale_harmonic_smooth isOpen_ball (relativeFloor_pos hc) sites band
    (fun b _ e => (w b e).2) mom z ha hm
  exact ⟨(w z hm).1,(w z hm).2,h,h.negative isOpen_ball (w z hm).1 (w z hm).2 mom⟩

end Ricci5.Kummer.Forms.IndependentMarking
