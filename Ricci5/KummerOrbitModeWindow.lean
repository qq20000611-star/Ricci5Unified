import Ricci5.KummerOrbitModeMultiplier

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
local instance instModeWindowTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

abbrev modeDisk := closedBall (0:C2) (1/4)

theorem modeDisk_sub : modeDisk ⊆ modeBall :=
  closedBall_subset_ball (by norm_num)

variable (b : ModeSite)

def ModeSite.window := b.i.chart.source ∩ b.coord ⁻¹' ball (0:C2) (1/4)

theorem ModeSite.open_window : IsOpen b.window :=
  b.i.chart.isOpen_inter_preimage (isOpen_ball.preimage b.back_continuous)

theorem ModeSite.window_region : b.window ⊆ b.region :=
  fun _ hy => ⟨hy.1,modeDisk_sub (ball_subset_closedBall hy.2)⟩

theorem ModeSite.window_zero : b.point 0 ∈ b.window := by
  have h : (0:C2) ∈ modeBall := mem_ball_self (by norm_num)
  exact ⟨(b.mem_region h).1,show b.coord (b.point 0) ∈ ball 0 (1/4) by
    rw [b.coord_point h]; exact mem_ball_self (by norm_num)⟩

abbrev ModeSite.windowMeasure := flatMeasure.restrict b.window
abbrev ModeSite.formsL2 := Lp Two 2 b.windowMeasure
abbrev ModeSite.rowsL2 := Lp Period 2 b.windowMeasure

theorem ModeSite.window_coord :
    ∃ w : Resolved → ↥modeDisk, AEStronglyMeasurable w b.windowMeasure ∧
      ∀ y ∈ b.window, (w y).val = b.coord y := by
  classical
  let w := fun y => if hy : y ∈ b.window then
      (⟨b.coord y,ball_subset_closedBall hy.2⟩ : ↥modeDisk)
    else ⟨0,mem_closedBall_self (by norm_num)⟩
  have e (y) (hy : y ∈ b.window) : (w y).val = b.coord y := by simp [w,hy]
  have c : ContinuousOn w b.window := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (show ContinuousOn b.coord b.window from fun _ hy =>
      (b.coord_continuous (b.window_region hy)).continuousWithinAt).congr e
  exact ⟨w,c.aestronglyMeasurable b.open_window.measurableSet,e⟩

def ModeSite.localPair : ChartTriple →L[ℝ] Two →L[ℝ] Period :=
  let _ := two_finite
  LinearMap.toContinuousLinearMap {
    toFun := fun T : ChartTriple => ContinuousLinearMap.pi fun j : Fin 3 =>
      (2 * Complex.normSq b.i.areaCoefficient)⁻¹ • (axisCross (T j))
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro v
      funext j
      simp only [ContinuousLinearMap.pi_apply,_root_.add_apply,_root_.smul_apply,
        Pi.add_apply,map_add,smul_add]
    map_smul' := by
      intro r x
      apply ContinuousLinearMap.ext
      intro v
      funext j
      simp only [ContinuousLinearMap.pi_apply,_root_.smul_apply,Pi.smul_apply,map_smul,
        RingHom.id_apply,smul_eq_mul]
      ring }

variable {P : BackgroundScale} {R : ℝ}

theorem ModeSite.localPair_apply (s : ModeSlice P R) (act : b.active s.M)
    (V : Resolved → Two) {y : Resolved} (hy : y ∈ b.window) :
    b.localPair (b.triple s.M s.A s.seq (b.coord y)) (b.read s.M V (b.coord y)) =
      s.rows V y := by
  funext j
  have hx := b.window_region hy
  have k := b.scaled_pairing s.M (s.triple j) V hx.2
  have e : b.read s.M (s.triple j) (b.coord y) = b.triple s.M s.A s.seq (b.coord y) j :=
    s.sol.zoom_fundamental (act hx.2) j
  rw [b.point_coord hx,e,modePairing,framePair_swap] at k
  change (2 * Complex.normSq b.i.areaCoefficient)⁻¹ *
    axisCross (b.triple s.M s.A s.seq (b.coord y) j) (b.read s.M V (b.coord y)) = _
  rw [axisCross_apply,←div_eq_inv_mul]
  exact k


def ModeSite.stores (M : IndependentMarking) (V : Resolved → Two) (X : b.formsL2) : Prop :=
  ∀ᵐ y ∂b.windowMeasure, X y = b.read M V (b.coord y)

variable {S : Set Labels} {s : Labels → ModeSlice P R}

def ModeSite.smoothTriple (s : Labels → ModeSlice P R) (S : Set Labels) : Prop :=
  ∀ u ∈ S, ∀ x ∈ modeDisk, ContDiffAt ℝ ∞
    (fun z : Labels × C2 => b.triple (s z.1).M (s z.1).A (s z.1).seq z.2) (u,x)

theorem ModeSite.window_operator (op : IsOpen S)
    (act : ∀ u ∈ S, b.active (s u).M) (reg : b.smoothTriple s S) :
    ∃ B : Labels → b.formsL2 →L[ℝ] b.rowsL2, ContDiffOn ℝ ∞ B S ∧
      ∀ u ∈ S, ∀ V X, b.stores (s u).M V X →
        ∀ᵐ y ∂b.windowMeasure, B u X y = (s u).rows V y := by
  obtain ⟨w,hw,e⟩ := b.window_coord
  let f := fun z : Labels × C2 => b.localPair
    (b.triple (s z.1).M (s z.1).A (s z.1).seq z.2)
  have l : ContDiff ℝ ∞ (fun t : ChartTriple => b.localPair t) := by
    let _ := two_finite
    apply contDiff_clm_apply_iff.mpr
    intro V
    apply contDiff_pi.mpr
    intro j
    change ContDiff ℝ ∞ (fun t : ChartTriple => (2 * Complex.normSq b.i.areaCoefficient)⁻¹ * axisCross (t j) V)
    exact contDiff_const.mul ((axisCross.contDiff.comp (contDiff_apply ℝ Two j)).clm_apply contDiff_const)
  have c : ∀ u ∈ S, ∀ x ∈ modeDisk, ContDiffAt ℝ ∞ f (u,x) :=
    fun u hu x hx => l.contDiffAt.comp _ (reg u hu x hx)
  obtain ⟨B,cb,k⟩ := mode_multiply_smooth op hw c
  refine ⟨B,cb,?_⟩
  intro u hu V X hx
  filter_upwards [k u hu X,hx,ae_restrict_mem b.open_window.measurableSet] with y hy hxy my
  rw [hy,hxy,e y my]
  exact b.localPair_apply _ (act u hu) V my

theorem ModeSite.store_harmonic (s : ModeSlice P R) (a : Tip) :
    ∃ X, b.stores s.M (s.harmonic a) X := by
  let _ := two_finite
  have c : ContinuousOn (b.read s.M (s.harmonic a)) modeBall :=
    (s.data.full a).read_continuous (s.data.full_local a) b
  let f := fun y => b.read s.M (s.harmonic a) (b.coord y)
  have cv : ContinuousOn f b.window := c.comp
    (fun _ hy => (b.coord_continuous (b.window_region hy)).continuousWithinAt)
    (fun _ hy => (b.window_region hy).2)
  obtain ⟨L,bd⟩ := (isCompact_closedBall (0:C2) (1/4)).exists_bound_of_continuousOn
    (c.mono modeDisk_sub)
  have m : MemLp f 2 b.windowMeasure := by
    apply (memLp_const (μ:=b.windowMeasure) L).mono
      (cv.aestronglyMeasurable b.open_window.measurableSet)
    filter_upwards [ae_restrict_mem b.open_window.measurableSet] with y hy
    exact (bd _ (ball_subset_closedBall hy.2)).trans (Real.le_norm_self _)
  exact ⟨_,m.coeFn_toLp⟩

end Ricci5.Kummer.Forms.IndependentMarking
