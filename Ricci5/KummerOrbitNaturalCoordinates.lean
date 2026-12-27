import Ricci5.KummerOrbitNaturalPeriod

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


def relativeOutput (a : ℝ) (p ξ : Labels) := (a^2)⁻¹ • ξ - p

def periodInverse (a : ℝ) (p ξ : Labels) := preimageShift a p (relativeOutput a p ξ)

theorem relativeOutput_period {a : ℝ} (ha : 0 < a) (p z : Labels) :
    relativeOutput a p (relativePeriod a p z) = z := by
  change (a^2)⁻¹ • (a^2 • (p+z)) - p = z
  rw [inv_smul_smul₀ (pow_pos ha _).ne',add_sub_cancel_left]

theorem period_relativeOutput {a : ℝ} (ha : 0 < a) (p ξ : Labels) :
    relativePeriod a p (relativeOutput a p ξ) = ξ := by
  change a^2 • (p + ((a^2)⁻¹ • ξ - p)) = ξ
  rw [add_sub_cancel,smul_inv_smul₀ (pow_pos ha _).ne']

theorem relativeOutput_smooth (a : ℝ) (p : Labels) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (relativeOutput a p) :=
  by unfold relativeOutput; fun_prop

theorem relativePeriod_smooth (a : ℝ) (p : Labels) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (relativePeriod a p) :=
  by change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z : Labels => a^2 • (p+z)); fun_prop

/-- The chart is on physical period vectors. Its inverse returns relative labels. -/
structure PeriodCoordinates (a : ℝ) (p : Labels) (d : ℝ) (K : ℕ → ℝ)
    (F : Labels → Labels) : Prop where
  chart : ∃ e : OpenPartialHomeomorph Labels Labels, (⇑e = F) ∧
    (⇑e.symm = periodInverse a p) ∧ e.source = ball (0:Labels) d ∧
    (∀ z ∈ ball (0:Labels) (d/2), relativePeriod a p z ∈ e.target) ∧
    ∀ ξ ∈ e.target, ContDiffAt ℝ (⊤ : WithTop ℕ∞) (periodInverse a p) ξ
  analytic : ∀ u ∈ ball (0:Labels) d, ContDiffAt ℝ (⊤ : WithTop ℕ∞) F u
  formula : EqOn F (correctedPeriods a p) (ball (0:Labels) d)
  jets : ∀ u ∈ ball (0:Labels) d, ∀ n, ‖iteratedFDeriv ℝ n (F - relativePeriod a p) u‖ ≤ K n * a^6

theorem period_coordinates {a d : ℝ} (ha : 0 < a) {p : Labels} {K : ℕ → ℝ}
    (fwd : ∀ u ∈ ball (0:Labels) (d/2),
      forwardShift a p u ∈ ball (0:Labels) d ∧
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (forwardShift a p) u ∧
      preimageShift a p (forwardShift a p u) = u ∧
      ∀ n, ‖iteratedFDeriv ℝ n (correctedPeriods a p - relativePeriod a p) u‖ ≤ K n * a^6)
    (back : ∀ z ∈ ball (0:Labels) d, ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift a p) z ∧
      forwardShift a p (preimageShift a p z) = z)
    (inner : MapsTo (preimageShift a p) (ball (0:Labels) (d/2/2)) (ball (0:Labels) (d/2)))
    {F : Labels → Labels} (eq : EqOn F (correctedPeriods a p) (ball (0:Labels) (d/2))) :
    PeriodCoordinates a p (d/2) K F := by
  let U := ball (0:Labels) (d/2)
  let W := (relativeOutput a p) ⁻¹' ball (0:Labels) d
  let V := W ∩ (periodInverse a p) ⁻¹' U
  have wo : IsOpen W := isOpen_ball.preimage (relativeOutput_smooth a p).continuous
  have inv (ξ) (hξ : ξ ∈ W) : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (periodInverse a p) ξ :=
    (back _ hξ).1.comp ξ (relativeOutput_smooth a p).contDiffAt
  have vo : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro ξ hξ
    exact inter_mem (wo.mem_nhds hξ.1)
      ((inv ξ hξ.1).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hξ.2))
  have ff (x) (hx : x ∈ U) : F x = relativePeriod a p (forwardShift a p x) :=
    (eq hx).trans (corrected_identity a p x).symm
  have sm (x) (hx : x ∈ U) : ContDiffAt ℝ (⊤ : WithTop ℕ∞) F x := by
    apply ((relativePeriod_smooth a p).contDiffAt.comp x (fwd x hx).2.1).congr_of_eventuallyEq
    exact Filter.Eventually.mono (show ∀ᶠ z in 𝓝 x, z ∈ U from isOpen_ball.mem_nhds hx) ff
  have left (x) (hx : x ∈ U) : periodInverse a p (F x) = x := by
    rw [ff x hx,periodInverse,relativeOutput_period ha]
    exact (fwd x hx).2.2.1
  have fmem (x) (hx : x ∈ U) : F x ∈ W := by
    change relativeOutput a p (F x) ∈ ball (0:Labels) d
    rw [ff x hx,relativeOutput_period ha]
    exact (fwd x hx).1
  let e : OpenPartialHomeomorph Labels Labels := {
    toFun := F
    invFun := periodInverse a p
    source := U
    target := V
    map_source' := fun x hx => ⟨fmem x hx,show periodInverse a p (F x) ∈ U by rwa [left x hx]⟩
    map_target' := fun _ h => h.2
    left_inv' := left
    right_inv' := by
      intro ξ hξ
      rw [ff _ hξ.2,periodInverse,(back _ hξ.1).2,period_relativeOutput ha]
    open_source := isOpen_ball
    open_target := vo
    continuousOn_toFun := fun x hx => (sm x hx).continuousAt.continuousWithinAt
    continuousOn_invFun := fun ξ hξ => (inv ξ hξ.1).continuousAt.continuousWithinAt }
  refine ⟨⟨e,rfl,rfl,rfl,?_,fun ξ hξ => inv ξ hξ.1⟩,sm,eq,?_⟩
  · intro z hz
    have zz := inner hz
    have hz' : z ∈ ball (0:Labels) d := by
      have l := dist_nonneg (x:=z) (y:=(0:Labels))
      rw [mem_ball] at hz ⊢
      linarith
    change relativeOutput a p (relativePeriod a p z) ∈ ball (0:Labels) d ∧
      periodInverse a p (relativePeriod a p z) ∈ U
    rw [periodInverse,relativeOutput_period ha]
    exact ⟨hz',zz⟩
  intro x hx n
  have he := eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
  rw [((he.sub (EventuallyEq.rfl (f:=relativePeriod a p))).iteratedFDeriv ℝ n).eq_of_nhds]
  exact (fwd x hx).2.2.2 n


theorem PeriodCoordinates.requested_rate {a d : ℝ} {p : Labels} {K : ℕ → ℝ}
    {F : Labels → Labels} (h : PeriodCoordinates a p d K F) (ha : a ∈ Ioc (0:ℝ) 1)
    (kp : ∀ n, 0 < K n) {u : Labels} (hu : u ∈ ball (0:Labels) d) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (F - relativePeriod a p) u‖ ≤ K n * a^(181/32:ℝ) := by
  apply (h.jets u hu n).trans
  apply mul_le_mul_of_nonneg_left _ (kp n).le
  simpa using Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2 (by norm_num : (181/32:ℝ) ≤ 6)

open scoped Matrix.Norms.Operator
theorem uniform_coordinates {C d : ℝ} (hd : 0 < d) :
    ∃ (ε : ℝ) (K : ℕ → ℝ), 0 < ε ∧ (∀ n, 0 < K n) ∧
    ∀ a ∈ Ioo (0:ℝ) ε, ∀ p : Labels, ‖p‖ ≤ C →
      (∀ u ∈ ball (0:Labels) (d/2), forwardShift a p u ∈ ball (0:Labels) d ∧
        preimageShift a p (forwardShift a p u) = u ∧
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => normalizer a (p+z)) u ∧
        ∀ n, ‖iteratedFDeriv ℝ n (forwardShift a p - id) u‖ ≤ K n * a^4) ∧
      ∀ F : Labels → Labels, EqOn F (correctedPeriods a p) (ball (0:Labels) (d/2)) →
        PeriodCoordinates a p (d/2) K F := by
  obtain ⟨ε,K,ep,kp,f⟩ := forward_control (C:=C) hd
  obtain ⟨r,_,rp,_,g⟩ := PeriodChart.shifts (C:=C) (show 0 < 2*d by positivity)
  obtain ⟨s,_,sp,_,j⟩ := PeriodChart.shifts (C:=C) (half_pos hd)
  refine ⟨min ε (min r s),K,lt_min ep (lt_min rp sp),kp,?_⟩
  intro a ha p hp
  obtain ⟨ae,ar,as'⟩ := (by simpa only [lt_min_iff] using ha.2 : a < ε ∧ a < r ∧ a < s)
  have h := f a ⟨ha.1,ae⟩ p hp
  refine ⟨fun u hu => ⟨(h u hu).1,(h u hu).2.2.2.1,(h u hu).2.2.1,(h u hu).2.2.2.2.1⟩,?_⟩
  intro F eq
  apply period_coordinates ha.1 (d:=d)
    (fun u hu => ⟨(h u hu).1,(h u hu).2.1,(h u hu).2.2.2.1,(h u hu).2.2.2.2.2⟩) _
    (fun z hz => (j a ⟨ha.1,as'⟩ p hp z hz).1) eq
  intro z hz
  have b := g a ⟨ha.1,ar⟩ p hp z (by rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)])
  refine ⟨b.2.1,?_⟩
  rw [forwardShift,b.2.2.2.1,add_sub_cancel_left]

end Ricci5.Kummer.Forms.IndependentMarking
