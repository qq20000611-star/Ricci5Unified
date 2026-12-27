import Ricci5.KummerOrbitFlatPoint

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

/-- First correction, evaluated at the centre of a window at scale θρ.
The bound is uniform when θ is bounded below. -/
def FirstOuterWeight (M : IndependentMarking) (b : SmoothPotentialTriple)
    (R : ℝ) (m : ℕ) (H : ℝ) : Prop :=
  ∀ (w : Torus) [Nonempty (ChartIndex.window w).domain] (o : C2) {θ : ℝ}, 0 < θ →
    let y := (ChartIndex.window w).chart.symm o
    let ρ := radiusAt (R^8) y
    let r := θ*ρ
    R ≤ ρ → closedBall (0:C2) 2 ⊆ M.zoomDomain (.window w) o r r →
    ∀ (j : Fin 3) (l : List C2), l.length = m → (∀ v ∈ l, ‖v‖ ≤ 1) →
      θ^2 * physicalWeight (R^8) y * ‖mixedTwo l (scaledExact (.window w) o r r (b.val j)) 0‖ ≤
        H * errorSize (R^8)

theorem first_outer_weight :
    ∃ G : ℕ → ℝ, (∀ m, 0 < G m) ∧ ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
      M.Realizes p s → M.densityClose → ∀ {g : GaugeMetric} {A : Mat} {b : SmoothPotentialTriple},
      M.SolvesBalanceStep g A originTriple b →
      ∀ {R L : ℝ}, 0 < R → 0 ≤ L → M.energyGap b originTriple ≤ L*R^60 →
      ∀ m, M.FirstOuterWeight b R m (Real.sqrt (G m * L)) := by
  obtain ⟨C,cp,test⟩ := first_window_point
  obtain ⟨H,hp,est⟩ := all_first_windows
  refine ⟨fun m => C*H m,fun m => mul_pos cp (hp m),?_⟩
  intro M p s h det g A b eq R L rp lp base m w inst o θ tp y ρ r hy sub j l len dirs
  have pos : 0 < ρ := rp.trans_le hy
  have bp := test M h eq (est M h det eq le_rfl m) w o (mul_pos tp pos) sub j l len dirs
  have bo := M.outer_scale_energy rp lp base y hy
  let Z := ‖mixedTwo l (scaledExact (.window w) o r r (b.val j)) 0‖
  let W := physicalWeight (R^8) y
  let E := errorSize (R^8)
  have ep : 0 < E := Real.rpow_pos_of_pos (pow_pos rp _) _
  change (θ*ρ)^4 * Z^2 ≤ C*(H m * M.energyGap b originTriple) at bp
  change W^2 * M.energyGap b originTriple ≤ L * ρ^4 * E^2 at bo
  change θ^2 * W * Z ≤ Real.sqrt (C*H m*L) * E
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (mul_nonneg (mul_pos cp (hp m)).le lp)]
  apply le_of_mul_le_mul_left _ (pow_pos pos 4)
  linarith only [mul_le_mul_of_nonneg_left bp (sq_nonneg W),
    mul_le_mul_of_nonneg_left bo (mul_pos cp (hp m)).le]

end Ricci5.Kummer.Forms.IndependentMarking
