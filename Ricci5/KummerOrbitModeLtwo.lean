import Ricci5.KummerOrbitWindowRate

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
local instance instModeLtwoTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R G U B J L E V W : ℝ} {S : Set Labels}
    {s : Labels → ModeSlice P R} {b : ModeSite} {p : Labels}

/-- The local L² representatives are smooth at every fixed scale. The first
derivatives are uniformly bounded, and their difference is O(a²). -/
def ModeWindowRegular (s : Labels → ModeSlice P R) (S : Set Labels)
    (b : ModeSite) (K N : ℝ) : Prop :=
  ∀ i : Tip, ∃ X Y : Labels → b.formsL2,
    ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
    ∀ v ∈ S, b.stores (s v).M ((s v).harmonic i) (X v) ∧
      b.stores (s v).M ((s v).negative i) (Y v) ∧
      ‖fderiv ℝ X v‖ ≤ K ∧ ‖fderiv ℝ Y v‖ ≤ K + N ∧
      ‖fderiv ℝ X v - fderiv ℝ Y v‖ ≤ (R^8)^2 * N

theorem mode_window_regular (op : IsOpen S) (gp : 0 < G)
    (wp : 0 ≤ W) (hr : R ≤ 1) (ctrl : ∀ u ∈ S, b.controls (s u) G)
    (act : ∀ u ∈ S, b.active (s u).M)
    (h : SmoothHarmonicWindow s S b) (k : SmoothNegativeWindow s S b)
    (per : ∀ u ∈ S, (s u).AtPeriod (relativePeriod (R^8) p u) L)
    (size : ∀ u ∈ S, ‖p+u‖ ≤ W)
    (est : ∀ u ∈ S, ∀ v ∈ S, (s u).HarmonicEstimate (s v) ‖u-v‖⁻¹ B L J E U V) :
    ModeWindowRegular s S b (Real.sqrt (G*U)) (positiveWindowRate G B W) := by
  intro i
  obtain ⟨X,cx,hx⟩ := h i
  obtain ⟨Y,cy,hy⟩ := k i
  refine ⟨X,Y,cx,cy,?_⟩
  intro v hv
  have dh : ‖fderiv ℝ X v‖ ≤ Real.sqrt (G*U) :=
    window_fderiv_bound op (Real.sqrt_nonneg _) hv
      (fun u hu => (ctrl u hu).harmonic gp (est u hu v hv) i (hx u) (hx v))
  have np : 0 ≤ positiveWindowRate G B W := by unfold positiveWindowRate; positivity
  have dp : ‖fderiv ℝ X v - fderiv ℝ Y v‖ ≤ (R^8)^2 * positiveWindowRate G B W := by
    have dx := (cx.contDiffAt (op.mem_nhds hv)).differentiableAt (by simp)
    have dy := (cy.contDiffAt (op.mem_nhds hv)).differentiableAt (by simp)
    rw [←(dx.hasFDerivAt.sub dy.hasFDerivAt).fderiv]
    apply window_fderiv_bound op (by positivity) hv
    intro u hu
    have scale : ‖‖u-v‖⁻¹ • (u-v)‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
      by_cases q : ‖u-v‖ = 0
      · simp [q]
      · rw [inv_mul_cancel₀ q]
    exact (ctrl u hu).positive_ltwo (ctrl v hv) gp (act u hu) (act v hv)
      (per u hu) (per v hv) (size v hv) scale (est u hu v hv).1.1.1 i
      (ModeSite.stores.positive (act u hu) i (hx u) (hy u hu))
      (ModeSite.stores.positive (act v hv) i (hx v) (hy v hv))
  refine ⟨hx v,hy v hv,dh,?_,dp⟩
  have le := pow_le_one₀ (pow_pos (s v).pos 8).le (pow_le_one₀ (s v).pos.le hr) (n:=2)
  calc
    _ = ‖fderiv ℝ X v - (fderiv ℝ X v - fderiv ℝ Y v)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le (fderiv ℝ X v) (fderiv ℝ X v - fderiv ℝ Y v)).trans (add_le_add dh
      (dp.trans (mul_le_of_le_one_left np le)))


open scoped Matrix.Norms.Operator

/-- Actual prescribed-period slices, with a covering by compatible windows
and uniform first relative L² derivative bounds on every such window. -/
theorem prescribed_mode_ltwo {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
        ModeWindowRegular s (ball 0 d) z.site K N) ∧
      ∀ u ∈ ball (0:Labels) d, ∀ v ∈ ball (0:Labels) d,
        (s u).HarmonicEstimate (s v) ‖u-v‖⁻¹ B L J E U V ∧
        ∀ a : ℝ, ‖a • (u-v)‖ ≤ 1 → (s u).HarmonicEstimate (s v) a B L J E U V := by
  obtain ⟨d,r,L,B,J,E,U,V,dp,rp,lp,bp,jp,ep,up,vp,f⟩ := prescribed_harmonic_smooth hc hC
  obtain ⟨G,gp,bd⟩ := ModeSite.controls_uniform (relativeFloor_pos hc) (shiftFactor c C)
  refine ⟨d,min r 1,L,B,J,E,U,V,Real.sqrt (G*U),positiveWindowRate G B (C+d),dp,
    by positivity,lp,bp,jp,ep,up,vp,Real.sqrt_nonneg _,by unfold positiveWindowRate; positivity,?_⟩
  intro R hr p bounds
  obtain ⟨rr,rl⟩ := lt_min_iff.mp hr.2
  obtain ⟨σ,M,P,T,s,atlas,joint,sites,band,reg,windows,est⟩ := f R ⟨hr.1,rr⟩ p bounds
  refine ⟨σ,M,P,T,s,atlas,joint,sites,band,reg,?_,est⟩
  intro z ha hm
  obtain ⟨act,sm,h,k⟩ := windows z ha hm
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    fun i => (mag_sup _).1.trans (bounds i).2
  have size (u) (hu : u ∈ ball (0:Labels) d) : ‖p+u‖ ≤ C+d :=
    (norm_add_le p u).trans (add_le_add np (mem_ball_zero_iff.mp hu).le)
  have per (u) (hu : u ∈ ball (0:Labels) d) :
      (s u).AtPeriod (relativePeriod (R^8) p u) L := (reg u hu).2.2.2.2.2.2.2
  exact ⟨act,sm,mode_window_regular isOpen_ball gp (by positivity) rl.le
    (fun u hu => bd _ (band u hu) z ha hm) act h k per size
    (fun u hu v hv => (est u hu v hv).1)⟩

end Ricci5.Kummer.Forms.IndependentMarking
