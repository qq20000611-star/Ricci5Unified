import Ricci5.KummerOrbitDiskJoint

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
local instance instModeJointTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R d L K N : ℝ} {p : Labels}
    {s : Labels → ModeSlice P R} {b : ModeSite}

theorem ModeSite.jointTriple.omega_joint (h : b.jointTriple s (ball 0 d))
    (act : ∀ u ∈ ball (0:Labels) d, b.active (s u).M)
    (reg : ModeWindowRegular s (ball 0 d) b K N) (i : Tip) :
    ContDiffOn ℝ ∞ (fun z : Labels × C2 => b.omega s i z.1 z.2)
      (ball 0 d ×ˢ ball 0 (1/4)) := by
  intro z hz
  obtain ⟨a,ua,ad⟩ := exists_between (mem_ball.mp hz.1)
  obtain ⟨r,xr,rt⟩ := exists_between (mem_ball.mp hz.2)
  have sm : ∀ u ∈ ball (0:Labels) a, ∀ x ∈ ball (0:C2) (1/4), ContDiffAt ℝ ∞ (b.omega s i u) x :=
    fun u hu x hx => ((h.normal act i u (ball_subset_ball ad.le hu)).1 x
      (modeDisk_sub (ball_subset_closedBall hx))).1
  have tower : DiskTower (ball 0 a) r (b.omega s i) := by
    intro l
    refine ⟨disk_uniform_jets isOpen_ball (dist_nonneg.trans_lt xr) rt sm
      (h.omega_orders act reg ad i) l,?_⟩
    intro u hu x hx
    exact ((jet_smooth l (sm u hu x (ball_subset_ball rt.le hx))).differentiableAt
      (by simp)).differentiableWithinAt
  exact ((tower.joint isOpen_ball).contDiffAt
    ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show z ∈ ball (0:Labels) a ×ˢ ball (0:C2) r from ⟨ua,xr⟩))).contDiffWithinAt

/-- Joint smoothness of the local coefficients of H, Ω and the tensor Z
in the scaled chart, with the scale held fixed. -/
def ModeJoint (s : Labels → ModeSlice P R) (S : Set Labels) (b : ModeSite) : Prop :=
  ∀ i : Tip,
    ContDiffOn ℝ ∞ (fun z : Labels × C2 => b.read (s z.1).M ((s z.1).harmonic i) z.2)
      (S ×ˢ ball 0 (1/4)) ∧
    ContDiffOn ℝ ∞ (fun z : Labels × C2 => b.omega s i z.1 z.2)
      (S ×ˢ ball 0 (1/4)) ∧
    ContDiffOn ℝ ∞ (fun z : Labels × C2 => b.tensorRead (s z.1).M (s z.1).A
      (s z.1).seq ((s z.1).Q i) z.2) (S ×ˢ ball 0 (1/4))

theorem ModeSite.jointTriple.mode_joint (h : b.jointTriple s (ball 0 d))
    (act : ∀ u ∈ ball (0:Labels) d, b.active (s u).M)
    (reg : ModeWindowRegular s (ball 0 d) b K N)
    (per : ∀ u ∈ ball (0:Labels) d, (s u).AtPeriod (relativePeriod (R^8) p u) L) :
    ModeJoint s (ball 0 d) b := by
  intro i
  have sub : ball (0:C2) (1/4) ⊆ modeBall := ball_subset_closedBall.trans modeDisk_sub
  have om := h.omega_joint act reg i
  have fr : ContDiffOn ℝ ∞ (fun z : Labels × C2 => b.familyFrame s z.1 z.2)
      (ball 0 d ×ˢ ball 0 (1/4)) :=
    fun z hz => (h z.1 hz.1 z.2 (sub hz.2)).contDiffWithinAt
  refine ⟨?_,om,?_⟩
  · have m : ContDiffOn ℝ ∞ (fun z : Labels × C2 =>
        (s z.1).M.seedMoment (s z.1).A (s z.1).seq i) (ball 0 d ×ˢ ball 0 (1/4)) :=
      (ModeSlice.moment_smooth per i).comp contDiffOn_fst (fun _ hz => hz.1)
    apply (om.add ((mode_positive_operator.comp_contDiffOn fr).clm_apply m)).congr
    intro z hz
    exact ModeSite.read_split _ (act _ hz.1) i (sub hz.2)
  · intro z hz
    have w : UnitWedge (b.familyFrame s z.1 z.2) := unitWedge_of_gram b.i
      ((s z.1).sol.local_gram b.i b.o b.hr b.ht (act _ hz.1 (sub hz.2)))
    exact (tensorSlots_smooth (w:=(b.familyFrame s z.1 z.2,b.omega s i z.1 z.2)) w).comp_contDiffWithinAt
      z ((fr z hz).prodMk (om z hz))


open scoped Matrix.Norms.Operator

/-- Actual prescribed-period slices, with a covering by compatible windows
and jointly smooth H, Ω and Z on every such window. -/
theorem prescribed_mode_joint {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r L B J E U V K N : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ L ∧ 0 ≤ B ∧ 0 ≤ J ∧ 0 ≤ E ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ K ∧ 0 ≤ N ∧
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
        ModeWindowRegular s (ball 0 d) z.site K N ∧
        z.site.jointTriple s (ball 0 d) ∧ ModeJoint s (ball 0 d) z.site) ∧
      ∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        (s u).HarmonicEstimate (s v) ‖u-v‖⁻¹ B L J E U V ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).HarmonicEstimate (s v) a B L J E U V := by
  obtain ⟨d,r,L,B,J,E,U,V,K,N,dp,rp,lp,bp,jp,ep,up,vp,kp,np,f⟩ := prescribed_mode_ltwo hc hC
  refine ⟨d,r,L,B,J,E,U,V,K,N,dp,rp,lp,bp,jp,ep,up,vp,kp,np,?_⟩
  intro R hr p bounds
  obtain ⟨σ,M,P,T,s,atlas,joint,sites,band,reg,windows,est⟩ := f R hr p bounds
  refine ⟨σ,M,P,T,s,atlas,joint,sites,band,reg,?_,est⟩
  intro z ha hm
  obtain ⟨act,sm,win⟩ := windows z ha hm
  have tr := (joint.full_window (t:=s) atlas (fun u hu => by
    obtain ⟨v,h,i,_,_,k,l,_⟩ := reg u hu
    exact ⟨v,h,i,k,l⟩) z hm).2
  have per (u) (hu : u ∈ ball (0:Labels) d) :
      (s u).AtPeriod (relativePeriod (R^8) p u) L := (reg u hu).2.2.2.2.2.2.2
  exact ⟨act,sm,win,tr,tr.mode_joint act win per⟩

end Ricci5.Kummer.Forms.IndependentMarking
