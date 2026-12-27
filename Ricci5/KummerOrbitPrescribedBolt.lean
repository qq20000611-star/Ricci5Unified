import Ricci5.KummerOrbitBoltFrame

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

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
open CapScale

def boltWidth (d : ℝ) := min (1/8) ((d/8)^2/5)

theorem boltWidth_pos {d : ℝ} (hd : 0 < d) : 0 < boltWidth d :=
  lt_min (by norm_num) (by positivity)

theorem bolt_region {a r t d D : ℝ} (ha : 0 < a) (hr : a ≤ r) (hd : 0 < d)
    (lo : d*a ≤ t) (hi : t ≤ D*a) {z : C2} (hz : (a/r,z) ∈ frameRegion)
    (small : ‖z.2‖ < boltWidth d) :
    r/t ≤ max (8/d) D ∧ t/r ≤ max (8/d) D ∧ radiusSq (dilate r z) < t^2 := by
  have rp := ha.trans_le hr
  have tp := (mul_pos hd ha).trans_le lo
  have dp : 0 < D := pos_of_mul_pos_left (tp.trans_le hi) ha.le
  have sep : 1/4 ≤ a/r + ‖z.2‖ := hz.2
  have ratio : 1/8 < a/r := by linarith [(lt_min_iff.mp small).1]
  have tl : (d/8)*r < t := by
    have p := mul_lt_mul_of_pos_left ((lt_div_iff₀ rp).mp ratio) hd
    linarith
  refine ⟨le_max_of_le_left ((div_le_div_iff₀ tp hd).mpr (by linarith)),
    le_max_of_le_right ((div_le_iff₀ rp).mpr (hi.trans (mul_le_mul_of_nonneg_left hr dp.le))),?_⟩
  have norm : ‖z.1‖ ≤ 2 := (norm_fst_le z).trans (mem_closedBall_zero_iff.mp hz.1.2)
  have ub : CapMetric.weight z.1 ≤ 5 := by
    rw [CapMetric.weight,Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z.1]
  have rad : radiusSq z < (d/8)^2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ub (norm_nonneg z.2))
    linarith [(lt_min_iff.mp small).2]
  rw [dilate_radius]
  exact (mul_lt_mul_of_pos_left rad (sq_pos_of_pos rp)).trans
    (by rw [← mul_pow,mul_comm r]; exact pow_lt_pow_left₀ tl (by positivity) (by decide))

theorem prescribed_bolt_strip {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d D ε : ℝ, 0 < d ∧ 0 < ε ∧ ∀ R : ℝ, 0 < R → R^8 < ε → ∀ p : Labels,
    (∀ b, magnitude (p b) ∈ Icc c C) → ∀ u ∈ ball (0:Labels) (c/8),
    ∀ (M : IndependentMarking) (s : Tip → Bool),
    M.Realizes (relativePeriod (R^8) p (preimageShift (R^8) p u)) s → ∀ b,
    (M.tip b).scale.a ∈ Icc (d*R^8) (D*R^8) := by
  obtain ⟨ε,_,ep,_,h⟩ := PeriodChart.shifts (C := C) (by positivity : 0 < c/4)
  refine ⟨Real.sqrt (c/4 / Real.pi),shiftFactor c C,ε,by positivity,ep,?_⟩
  intro R hr he p hp u hu M s hm b
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    (fun b => (mag_sup _).1.trans (hp b).2)
  let v := preimageShift (R^8) p u
  have hv : ‖v‖ ≤ c/4 := (mem_ball_zero_iff.mp
    (h (R^8) ⟨pow_pos hr _,he⟩ p np u (by rwa [show c/4/2 = c/8 by ring])).1).le
  refine ⟨?_,(scale_strip hc hr hp hv hm b).1⟩
  have low : c/4 ≤ magnitude (p b + v b) := by
    apply le_trans _ (mag_sup _).1
    have t := norm_sub_le (p b+v b) (v b)
    rw [add_sub_cancel_right] at t
    linarith only [t,(norm_le_pi_norm v b).trans hv,(hp b).1,(mag_sup (p b)).2]
  rw [(M.ratios hr hm b).1,mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right low Real.pi_pos.le)) (by positivity)

def AwayFrameBound (M : IndependentMarking) (a G θ η : ℝ) : Prop :=
  ∀ (b : Tip) (s : Bool) (p : affineDomain), ‖p.val.1‖ ≤ 1 →
    radiusSq p.val < (3*coreRadius/4)^2 →
    let r := radiusAt a (chartParam b s p)
    ∀ x ∈ closedBall (0:C2) 2, η ≤ ‖(zoom (frameCenter p.val r) θ θ x).2‖ →
    ∀ l : List C2, Short l → l.length ≤ 8 →
      ‖jetList l (M.scaledFrame (.cap b s) p.val θ (θ*r^2)) x‖ ≤ G

theorem cap_frame_from_away {d : ℝ} (hd : 0 < d) (D : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (M : IndependentMarking) {a θ Z : ℝ}, 0 < a →
    θ ∈ Ioc (0:ℝ) (1/64) → (∀ b, (M.tip b).scale.a ∈ Icc (d*a) (D*a)) →
    M.AwayFrameBound a Z θ (boltWidth d) → M.CapFrameBound a (max G Z) θ := by
  obtain ⟨G,hg,bd⟩ := bolt_frame_jets (max (8/d) D) 8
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

end Ricci5.Kummer.Forms.IndependentMarking
