import Ricci5.KummerOrbitFixedLink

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
local instance instLinkNormalTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open CapScale Annular

/-- Fixed data on a rescaled annulus. The first two entries are a/r
and the clipped ratio of the chart and cutoff scales. -/
abbrev RingData := ℝ × ℝ × ℂ × C2 × C2 × C2

def ringData (a r : ℝ) (v w z : C2) : RingData :=
  (a/r,min (r^2/modeShell) ((1/8:ℝ)^2)⁻¹,linkRoot r z.2,v,w,z)

def ringRegion : Set RingData :=
  closedBall 0 64 ∩ {e | e.2.2.1 ^ 2 = e.2.2.2.2.2.2} ∩ {e | 1/8 ≤ ‖e.2.2.2.2.2.2‖}

theorem ringRegion_compact : IsCompact ringRegion := by
  apply IsCompact.inter_right _ (isClosed_le continuous_const (by fun_prop))
  exact (isCompact_closedBall _ _).inter_right (isClosed_eq (by fun_prop) (by fun_prop))

theorem ringRegion_mem {a r : ℝ} (ap : 0 < a) (lo : a ≤ r) {z v w : C2}
    (hz : ‖z‖ ≤ 2) (sep : 1/8 ≤ ‖z.2‖) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ringData a r v w z ∈ ringRegion := by
  have rp := ap.trans_le lo
  refine ⟨⟨mem_closedBall_zero_iff.mpr ?_,linkRoot_sq rp _⟩,sep⟩
  have ra : ‖a/r‖ ≤ 64 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact ((div_le_one rp).mpr lo).trans (by norm_num)
  have sp := modeShell_pos
  have sh : ‖min (r^2/modeShell) ((1/8:ℝ)^2)⁻¹‖ ≤ 64 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (min_le_right _ _).trans (by norm_num)
  have rt : ‖linkRoot r z.2‖ ≤ 64 := by
    have l := congrArg norm (linkRoot_sq rp z.2)
    rw [norm_pow] at l
    nlinarith only [l,(norm_snd_le z).trans hz]
  unfold ringData
  rw [Prod.norm_def,max_le_iff]; refine ⟨ra,?_⟩
  rw [Prod.norm_def,max_le_iff]; refine ⟨sh,?_⟩
  rw [Prod.norm_def,max_le_iff]; refine ⟨rt,?_⟩
  rw [Prod.norm_def,max_le_iff]; refine ⟨hv.trans (by norm_num),?_⟩
  rw [Prod.norm_def,max_le_iff]; exact ⟨hw.trans (by norm_num),hz.trans (by norm_num)⟩

def ringFrame (C d : ℝ) (σ : Tip → Bool) (i : Tip) : Set Labels :=
  frameInterior C d σ ∩ {p |
    Quaternion.normSq (frameProfile σ p i).1 = 1 ∧ -(1/2:ℝ) ≤ (frameProfile σ p i).1.re}

theorem ringFrame_compact (C : ℝ) {d : ℝ} (dp : 0 < d) (σ : Tip → Bool) (i : Tip) :
    IsCompact (ringFrame C d σ i) := by
  let K := {q : ℍ | Quaternion.normSq q = 1 ∧ -(1/2:ℝ) ≤ q.re}
  have ck : IsClosed K :=
    (isClosed_eq Quaternion.continuous_normSq continuous_const).inter
      (isClosed_le continuous_const Quaternion.continuous_re)
  have h : ContinuousOn (fun p => (frameProfile σ p i).1) (frameInterior C d σ) :=
    fun _ hp => (contDiffAt_pi.mp (frame_regular (frameInterior_admissible dp hp)) i).fst.continuousAt.continuousWithinAt
  have c := frameInterior_compact C d σ
  exact c.of_isClosed_subset (h.preimage_isClosed_of_isClosed c.isClosed ck) inter_subset_left

def ringAxis (s : Bool) (σ : Tip → Bool) (i : Tip) (x : Labels × RingData) :=
  let e := x.2
  linkAxis s (1/8) e.2.1 (star (frameProfile σ x.1 i).1) e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2

def ringMode (s : Bool) (σ : Tip → Bool) (i : Tip) (x : Labels × RingData) :=
  let b := (frameProfile σ x.1 i).2.1
  b^2 * (2/Real.pi) * deriv (ringAxis s σ i x) ((b*x.2.1)^4)

theorem ringMode_smooth {C d : ℝ} (dp : 0 < d) (s : Bool) (σ : Tip → Bool) (i : Tip)
    (x : Labels × RingData) (hx : x ∈ ringFrame C d σ i ×ˢ ringRegion) :
    ContDiffAt ℝ ∞ (ringMode s σ i) x := by
  let b := fun y : Labels × RingData => (frameProfile σ y.1 i).2.1
  let t := fun y : Labels × RingData => (b y*y.2.1)^4
  have pf := contDiffAt_pi.mp (frame_regular (frameInterior_admissible dp hx.1.1)) i
  have h : ContDiffAt ℝ ∞ b x := pf.snd.fst.comp x contDiffAt_fst
  have k : ContDiffAt ℝ ∞ t x := (h.mul contDiffAt_snd.fst).pow 4
  have g : ContDiffAt ℝ ∞ (Function.uncurry (ringAxis s σ i)) (x,t x) := by
    have e : ContDiffAt ℝ ∞ (fun y : (Labels × RingData) × ℝ => y.1.2) (x,t x) :=
      contDiffAt_fst.snd
    have q : ContDiffAt ℝ ∞ (fun y : (Labels × RingData) × ℝ =>
        star (frameProfile σ y.1.1 i).1) (x,t x) :=
      quatStar.contDiff.contDiffAt.comp (x,t x) (pf.fst.comp (f:=fun y => y.1.1) (x,t x) contDiffAt_fst.fst)
    exact linkAxis_smooth s contDiffAt_const contDiffAt_snd e.snd.fst q e.snd.snd.fst
      e.snd.snd.snd.snd.snd e.snd.snd.snd.fst e.snd.snd.snd.snd.fst
      (by norm_num : (0:ℝ) < 1/8) (show 0 ≤ t x by unfold t; positivity)
      ((Quaternion.normSq_star _).trans hx.1.2.1) (by simpa [quatStar] using hx.1.2.2)
      hx.2.1.2 (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/8) hx.2.2))
  have df := ContDiffAt.fderiv (f:=ringAxis s σ i) g k (m:=∞) (by simp)
  exact ((h.pow 2).mul contDiffAt_const).mul (df.clm_apply (contDiffAt_const (c:=(1:ℝ))))


theorem ringMode_bounds (C : ℝ) {d : ℝ} (dp : 0 < d) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧
    ∀ (s : Bool) (σ : Tip → Bool) (i : Tip) (e : RingData), e ∈ ringRegion →
      ∀ p u : Labels, p+u ∈ ringFrame C d σ i →
      let f := fun w => ringMode s σ i (p+w,e)
      ContDiffAt ℝ ∞ f u ∧ ∀ n, ‖iteratedFDeriv ℝ n f u‖ ≤ B n := by
  let I := Bool × (Tip → Bool) × Tip
  have aux (n : ℕ) (k : I) :=
    compact_mixed_jets ((ringFrame_compact C dp k.2.1 k.2.2).prod ringRegion_compact)
      (ringMode_smooth dp k.1 k.2.1 k.2.2) n 0
  choose B bp bd using fun n => finite_uniform_rate (aux n)
  refine ⟨B,bp,?_⟩
  intro s σ i e he p u hu f
  let A := ContinuousLinearMap.inl ℝ Labels RingData
  let o := (p,e)
  have a (v : Labels) (hv : ‖v‖ ≤ 1) : ‖A v‖ ≤ 1 := by
    change ‖(v,(0:RingData))‖ ≤ 1
    rw [Prod.norm_def]
    exact max_le hv (by simp)
  have eq (v : Labels) : o+(0 : C2 →L[ℝ] Labels × RingData) 0 + A v = (p+v,e) := by
    rw [map_zero,add_zero]
    change (p+v,e+0) = _
    rw [add_zero]
  have q : o+(0 : C2 →L[ℝ] Labels × RingData) 0 + A u ∈ ringFrame C d σ i ×ˢ ringRegion := by
    rw [eq]; exact ⟨hu,he⟩
  have sm : ContDiffAt ℝ ∞ f u :=
    (ringMode_smooth dp s σ i (p+u,e) ⟨hu,he⟩).comp (f:=fun v => (p+v,e)) u
      ((contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_const)
  refine ⟨sm,fun n => grid_frechet_bound sm ?_⟩
  intro l sh len
  obtain ⟨_,le,est⟩ := bd n (s,σ,i)
  have w := (est o A 0 a (by simp) u 0 q l sh len).2 [] (by simp [Short]) le_rfl
  simp only [jetList,eq] at w
  exact w.trans le

end Ricci5.Kummer.Forms.IndependentMarking
