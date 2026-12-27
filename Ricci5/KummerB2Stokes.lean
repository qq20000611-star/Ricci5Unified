import Ricci5.KummerB2Pieces
import Ricci5.KummerB2IBP

/-! # Stokes' theorem on the marked fibre, directly in its measure charts -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Y ι : Type*} [TopologicalSpace Y] {R : ℝ} {site : Y → ι}

namespace Cover
variable (C : Cover R site)

open Schauder.SecondOrder.Change
open MeasureTheory
variable {g : ι → X → Mx} {W : ι → X → X} {φ : Y → ℝ}

variable [MeasurableSpace Y]

/-- The coordinate characterization of the Riemannian volume density. -/
def Volume (g : ι → X → Mx) (μ : Measure Y) (J : Y → ℝ) :=
  ∀ (i : ι) (f : Y → ℝ), Continuous f → (∀ y ∉ C.patch i, f y = 0) →
    (∫ y, f y * J y ∂μ) = ∫ x in ball (0:X) R, f (C.chart i x) * Local.density (g i) x

variable {C} {μ : Measure Y} {J : Y → ℝ}

namespace Vector
variable (b : C.Vector g W)
include b

theorem piece_integral [FlatShape] [T2Space Y] (v : C.Volume g μ J) (P : C.Partition) (i) :
    (∫ y, read (site:=site) (div g (C.times (P.weight i) W)) y * J y ∂μ) = 0 := by
  have h := b.multiply (P.smooth i)
  rw [v i _ h.continuous (P.off_patch i)]
  refine Eq.trans ?_ (Local.integral_divergence (W:=P.piece W i) (b.reg i) ?_
    (P.piece_zero W i) C.pos)
  · apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [h.compatible.at_chart i x hx,P.piece_div g W hx]
  · exact fun x hx => ((h.smooth i x hx).of_le (by norm_num)).congr_of_eventuallyEq
      (P.piece_near W hx)

variable [FlatShape] [CompactSpace Y] [OpensMeasurableSpace Y]

theorem integrable (hJ : Integrable J μ) :
    Integrable (fun y => read (site:=site) (div g W) y * J y) μ := by
  obtain ⟨d,hd⟩ := isCompact_univ.exists_bound_of_continuousOn b.continuous.continuousOn
  exact hJ.bdd_mul b.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => hd y (mem_univ _))

theorem stokes [T2Space Y] (v : C.Volume g μ J) (hJ : Integrable J μ) :
    (∫ y, read (site:=site) (div g W) y * J y ∂μ) = 0 := by
  obtain ⟨P⟩ := C.partition
  have eq y : read (site:=site) (div g W) y * J y =
      ∑ i ∈ P.index, read (site:=site) (div g (C.times (P.weight i) W)) y * J y := by
    rw [← Finset.sum_mul]
    exact congrArg (· * J y) (P.add b (site y) _ (mem_ball_self C.pos)).symm
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => (b.multiply (P.smooth i)).integrable hJ)]
  exact Finset.sum_eq_zero fun i _ => b.piece_integral v P i
end Vector
end Cover
end Ricci5.Kummer.AxialGauge
