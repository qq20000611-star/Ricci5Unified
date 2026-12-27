import Ricci5.KummerOrbitProjectionControl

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
local instance instProjectionRateTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R m D B G H : ℝ} {s : Labels → ModeSlice P R} {S : Set Labels}

theorem ModeSlice.orbit_read (w : ModeSlice P R) (z : ModeSite) (h : z.active w.M) (j : Fin 3) :
    z.read w.M (w.orbitForm j) 0 = w.orbitSite z j := by
  have hx : (0:C2) ∈ modeBall := mem_ball_self (by norm_num)
  let U := w.M.atFrame (w.M.markedTest (axis (w.A j)))
  have a : z.read w.M (w.triple j) 0 = z.triple w.M w.A w.seq 0 j :=
    w.sol.zoom_fundamental (h hx) j
  have eq : w.triple j = U + w.orbitForm j := rfl
  have e : z.read w.M (U + w.orbitForm j) 0 =
      z.read w.M U 0 + z.read w.M (w.orbitForm j) 0 := by
    unfold ModeSite.read zoomField
    rw [Pi.add_apply,map_add]
  have k : z.read w.M U 0 = zoomTest (w.M.markedTest (axis (w.A j))) z.i z.o z.r z.t 0 :=
    zoomField_test (h hx) (w.M.marked_regular rfl)
  rw [eq,e,k] at a
  exact add_left_cancel a

theorem orbit_evaluation :
    SiteEvaluation (P:=P) (R:=R) ModeSlice.orbitSite ModeSlice.orbitForm m D := by
  intro w t z hm j V
  have hx : (0:C2) ∈ modeBall := mem_ball_self (by norm_num)
  have act : z.site.active w.M := by
    have h := z.active
    unfold ModeSite.active zoomDomain activeChart at h ⊢
    rwa [w.atlas,←hm]
  have e := z.site.scaled_pairing t.M (w.orbitForm j) V hx
  rw [z.site_zero,z.site.read_same (t.same_atlas w) (w.orbitForm j),w.orbit_read z.site act] at e
  rw [axisCross_apply]
  exact e.symm

def orbitRateCost (B G : ℝ) := 3 * (2 * bilinearSize axisCross * B)^2 * G

theorem SiteRate.orbit_step
    (rate : SiteRate ModeSlice.orbitSite s S m D (B*(R^8)^2))
    (gp : 0 < G) (g : DualSiteBound m D G) (bp : 0 ≤ B) (cv : Convex ℝ S)
    {u v : Labels} (hu : u ∈ S) (hv : v ∈ S) (ht : (s u).inBand m D)
    {a : ℝ} (scale : ‖a • (u-v)‖ ≤ 1) (b : Tip) (y : Resolved) :
    rowSquare ((s u).orbitChange (s v) a ((s u).M.comparisonField b) y) ≤
      orbitRateCost B G * (R^8)^4 * (s u).M.comparisonEnergy b y := by
  have rev : ‖a • (v-u)‖ ≤ 1 := by rwa [norm_smul,norm_sub_rev,←norm_smul]
  let X := (s u).M.comparisonField b
  let Y := (s u).orbitChange (s v) a X y
  have bd (j : Fin 3) : Y j * Y j ≤
      (2 * bilinearSize axisCross * (B*(R^8)^2) * 1)^2 * G * (s u).M.comparisonEnergy b y := by
    have l := rate.test_bound orbit_evaluation gp g (by positivity) cv hv hu ht rev y j X
    rw [modePairing,Pi.smul_apply,Pi.sub_apply,framePair_smul,framePair_sub,mul_pow,sub_sq_comm] at l
    unfold X at l
    rw [ModeSlice.energy,comparisonField_energy] at l
    change framePair _ (X y) ((a • ((s u).orbitForm j - (s v).orbitForm j)) y) *
      framePair _ (X y) ((a • ((s u).orbitForm j - (s v).orbitForm j)) y) ≤ _
    rw [←sq,framePair_swap,Pi.smul_apply,Pi.sub_apply,framePair_smul,framePair_sub,mul_pow]
    exact l
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bd j)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    orbitRateCost]
  ring


theorem ModeSlice.marked_step {u v : Labels} {a J : ℝ}
    (x z : ModeSlice P R) (scale : ‖a • (u-v)‖ ≤ 1) (jp : 0 ≤ J)
    (b : Tip) (y : Resolved)
    (h : ∀ j, |x.markedProjection b y j - z.markedProjection b y j| ≤ J * ‖u-v‖ * (R^8)^2) :
    x.markedCost z a b y ≤ (3 * J^2) * (R^8)^4 := by
  have bd (j : Fin 3) :
      |(a • (x.markedProjection b y - z.markedProjection b y)) j| ≤ J*(R^8)^2 := by
    rw [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_mul]
    apply (mul_le_mul_of_nonneg_left (h j) (abs_nonneg a)).trans
    rw [norm_smul,Real.norm_eq_abs] at scale
    exact (show _ = (J * (R^8)^2) * (|a| * ‖u-v‖) by ring).trans_le
      (mul_le_of_le_one_right (by positivity) scale)
  exact (rowSquare_le bd).trans_eq (by ring)

theorem orbit_gain_uniform (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ R ∈ Ioo (0:ℝ) η,
      (K*gain (R^8))^2 ≤ 1/256 ∧ (K*gain (R^8))^2 ≤ K^2*(R^8)^4 := by
  obtain ⟨r,rp,sm⟩ := gain_small |K| 1 (by norm_num : (0:ℝ) < 1/16)
  refine ⟨min r 1,by positivity,?_⟩
  intro R hr
  obtain ⟨rt,rl⟩ := lt_min_iff.mp hr.2
  have gp : 0 ≤ gain (R^8) := Real.rpow_nonneg (by positivity) _
  constructor
  · have i : |K*gain (R^8)| ≤ 1/16 := by
      rw [abs_mul,abs_of_nonneg gp]
      exact (sm R ⟨hr.1,rt⟩).1.le
    simpa only [sq_abs,show ((1:ℝ)/16)^2 = 1/256 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) i 2
  · rw [mul_pow]
    have g := gain_le_square (pow_pos hr.1 8) (pow_le_one₀ hr.1.le rl.le)
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ gp g 2).trans_eq (by ring)) (sq_nonneg _)


def tripleRateCost (B G : ℝ) := 3 * ((2 * bilinearSize axisCross * B * 1)^2 * G)

theorem ModeTripleRate.projected_step {J K F : ℝ}
    (rate : ModeTripleRate s S m D B)
    (corr : SiteRate ModeSlice.orbitSite s S m D (J*(R^8)^2))
    (gp : 0 < G) (g : DualSiteBound m D G) (bp : 0 ≤ B) (jp : 0 ≤ J) (fp : 0 ≤ F)
    (cv : Convex ℝ S) {u v : Labels} (hu : u ∈ S) (hv : v ∈ S)
    (ht : (s u).inBand m D) (hk : (s v).K = K)
    (small : (K*gain (R^8))^2 ≤ 1/256 ∧ (K*gain (R^8))^2 ≤ K^2*(R^8)^4)
    (bd : ∀ b y j, |(s u).markedProjection b y j - (s v).markedProjection b y j| ≤
      F * ‖u-v‖ * (R^8)^2)
    {a : ℝ} (scale : ‖a • (u-v)‖ ≤ 1) (b : Tip) :
    (∫ y, (s u).projectionCost (s v) a b y ∂flatMeasure) ≤
      projectionLimit (tripleRateCost B G) (orbitRateCost J G) (K^2) (3*F^2) * (R^8)^4 := by
  have rev : ‖a • (v-u)‖ ≤ 1 := by rwa [norm_smul,norm_sub_rev,←norm_smul]
  exact (s u).projection_integral (s v) b (by unfold tripleRateCost; positivity)
    (by unfold orbitRateCost; positivity) (sq_nonneg _) (by rw [hk];exact small.1)
    (by rw [hk];exact small.2) (rate.cost gp g bp cv hv hu ht rev)
    (corr.orbit_step gp g jp cv hu hv ht scale b)
    (fun y => ModeSlice.marked_step _ _ scale fp b y (bd b y))

end Ricci5.Kummer.Forms.IndependentMarking
