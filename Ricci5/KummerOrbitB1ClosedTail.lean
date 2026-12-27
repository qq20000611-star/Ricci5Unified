import Ricci5.KummerOrbitB1PhysicalFamily
import Ricci5.KummerCoreBall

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
local instance instOrbitB1ClosedTailTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


/-! Integral over the complement of the closed rescaled neighborhood.
The auxiliary tail region also contains the boundary. -/
namespace Length

variable {P : BackgroundScale} {R l a c C ε : ℝ} {d : ModeConstants c C}
  {s : Labels → ModeSlice P R} {ξ : Labels} {K L D : ℕ → ℝ}

theorem outside_subset (hl : 0 < l) {N : ℝ} (hr : 0 ≤ N*a) (hs : N*a < l*coreRadius)
    (b : Tip) : (core l b a N)ᶜ ⊆ tipTail b (N*a/l) := by
  intro y hy
  by_cases g : radius b (blowdown y) < gateRadius
  · right
    have t : (N*a)^2 < l^2 * denominator b (blowdown y) := by
      exact lt_of_not_ge fun h => hy ((closed_ball_iff hl hr hs b y).mpr ⟨g,h⟩)
    rw [div_pow]
    exact (div_le_iff₀' (pow_pos hl 2)).mpr t.le
  · exact Or.inl (le_of_not_gt g)

def ClosedTail (l a : ℝ) (s : Labels → ModeSlice P R) (u : Labels) (n : ℕ) (K : ℝ) : Prop :=
  ∀ (b : Tip) (j : Fin 3) (v : List Labels), ShortLabels v → v.length = n →
    ∀ E : TangentBases, isFrame l (s u) E → ∀ N : ℝ, 0 < N → N*a < l*coreRadius →
      let f := fun y => scaleRadius l (R^8) y ^ 2 * labelSquare s b j v u y (E y)
      IntegrableOn f (core l b a N)ᶜ (measure l) ∧
      Real.sqrt (∫ y in (core l b a N)ᶜ, f y ∂measure l) ≤ K * (a/N + a^2)

theorem PhysicalFamily.closed_tail {ha : 0 < a}
    (h : PhysicalFamily l d ε K L D ha ξ s) (hl : 0 < l)
    {u} (hu : u ∈ d.ball) (n : ℕ) : ClosedTail l a s u n (K n) := by
  intro b j v sh len E he N hn hs f
  have sub := outside_subset hl (mul_pos hn ha).le hs b
  have int := h.integrableTail u hu E he b j v (N*a)
  refine ⟨int.mono_set sub,le_trans (Real.sqrt_le_sqrt ?_) (h.tail u hu n b j v sh len E he N hn)⟩
  apply setIntegral_mono_set int _ (ae_of_all _ fun _ => @sub _)
  filter_upwards with y
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Length

end Ricci5.Kummer.Forms.IndependentMarking
