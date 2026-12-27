import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitFixedExterior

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


theorem fixed_outer_windows :
    ∃ θ d : ℝ, 0 < θ ∧ 0 < d ∧ ∀ R ∈ Ioo (0:ℝ) d,
      ∀ (M : IndependentMarking) (y : Resolved), y ∉ capZone → M.OuterWindow R θ y := by
  obtain ⟨m,mp,margin⟩ := fixed_margin
  obtain ⟨l,_,lp,_,lo⟩ := outer_fourth_bounds (show 0 < fixedS by unfold fixedS; core_bound)
  obtain ⟨D,dp,bd⟩ := RealGeometry.GaugeWeight.radius_upper
  let θ := m / (4*D)
  have tp : 0 < θ := by unfold θ;positivity
  refine ⟨θ,min 1 (l^(1/4:ℝ)),tp,lt_min one_pos (Real.rpow_pos_of_pos lp _),?_⟩
  intro R hR M y hy
  have ap := pow_pos hR.1 8
  have a1 := pow_le_one₀ hR.1.le (lt_min_iff.mp hR.2).1.le (n:=8)
  have le := (lo ap.le a1 y (far_active hy)).1
  have hp : R ≤ radiusAt (R^8) y := (lt_min_iff.mp hR.2).2.le.trans
    (Real.rpow_le_rpow lp.le le (by norm_num))
  obtain ⟨w,inst,o,eq,sub⟩ := margin y hy
  let i := ChartIndex.window w
  let ρ := radiusAt (R^8) y
  have rp : 0 < ρ := hR.1.trans_le hp
  have large : ρ ≤ D := bd ap a1 y
  refine ⟨hp,w,inst,o,eq,?_⟩
  intro x hx
  have mem : zoom o (θ*ρ) (θ*ρ) x ∈ ball o m := by
    rw [mem_ball,zoom,dist_eq_norm,add_sub_cancel_left]
    change ‖(θ*ρ) • x‖ < m
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos tp rp)]
    have cmp := mul_le_mul (mul_le_mul_of_nonneg_left large tp.le)
      (mem_closedBall_zero_iff.mp hx) (norm_nonneg _) (mul_pos tp dp).le
    have id : θ*D*2 = m/2 := by unfold θ;field_simp;norm_num
    exact cmp.trans_lt (id.trans_lt (half_lt_self mp))
  exact ⟨(sub mem).1,M.fixed_active (sub mem).2⟩

/-- A possible high maximum now has a cap representation strictly inside
the affine domain and lacks an admissible exterior window. -/
def CapPeakOrbit (M : IndependentMarking) (T : SmoothPotentialTriple → SmoothPotentialTriple)
    (R K θ δ : ℝ) (S : Finset Resolved) : Prop :=
  ∀ n : ℕ, (∀ j ≤ n, M.WeightedEnergyBall (R^8) K (T^[j] originTriple)) →
    let b := T^[n+1] originTriple
    ∀ (c : Tip) (side : Bool) (p : affineDomain), radiusSq p.val < (3*coreRadius/4)^2 →
    let y := chartParam c side p
    ¬M.OuterWindow R θ y →
    (∀ z, M.peakValue (R^8) b z ≤ M.peakValue (R^8) b y) →
    (K*errorSize (R^8))^2/2 < M.peakValue (R^8) b y →
    ∃ x ∈ S, y ∈ (boxFrame x).chart.source ∧
      physicalBox x y (R^8) δ ⊆ (boxFrame x).chart.target ∧
      let U := (boxFrame x).chart.symm '' physicalBox x y (R^8) δ
      flatMeasure.real U * (criticalWeight (R^8) y * M.negativeTotal b y) ≤
        2 * ∫ z in U, criticalWeight (R^8) z * M.negativeTotal b z ∂flatMeasure

theorem CapPeakOrbit.remaining {M : IndependentMarking} {T : SmoothPotentialTriple → SmoothPotentialTriple}
    {R K θ δ : ℝ} {S : Finset Resolved} (cap : M.CapPeakOrbit T R K θ δ S)
    (cover : ∀ y, y ∉ capZone → M.OuterWindow R θ y) :
    M.RemainingPeaks T R K θ δ S := by
  intro n prev b y no
  obtain ⟨c,s,p,eq,lt⟩ := capZone_coords (show y ∈ capZone by
    by_contra h;exact no (cover y h))
  subst y
  exact cap n prev c s p lt no

end Ricci5.Kummer.Forms.IndependentMarking
