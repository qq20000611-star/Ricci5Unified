import Ricci5.KummerB2Normal

/-! # Centred charts on a fixed fibre -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Y ι : Type*} [TopologicalSpace Y] {R : ℝ} {site : Y → ι}

structure Cover (R : ℝ) (site : Y → ι) where
  pos : 0 < R
  chart : ι → OpenPartialHomeomorph X Y
  source : ∀ i, ball 0 R ⊆ (chart i).source
  center : ∀ y, chart (site y) 0 = y
  transition : ∀ i k x, x ∈ ball (0:X) R → chart i x ∈ chart k '' ball 0 R →
    ContDiffAt ℝ ∞ ((chart k).symm ∘ chart i) x

namespace Cover
variable (C : Cover R site)

def Tr (i k : ι) : X → X := (C.chart k).symm ∘ C.chart i
def patch (i : ι) := C.chart i '' ball 0 R
def core (i : ι) := C.chart i '' closedBall 0 (R/2)

def Smooth (f : Y → ℝ) :=
  ∀ i x, x ∈ ball (0:X) R → ContDiffAt ℝ ∞ (f ∘ C.chart i) x

theorem patch_open (i) : IsOpen (C.patch i) :=
  (C.chart i).isOpen_image_of_subset_source isOpen_ball (C.source _)

theorem core_le (i) : C.core i ⊆ C.patch i :=
  image_mono (closedBall_subset_ball (half_lt_self C.pos))

theorem core_closed [T2Space Y] (i) : IsClosed (C.core i) :=
  ((isCompact_closedBall _ _).image_of_continuousOn ((C.chart i).continuousOn.mono
    ((closedBall_subset_ball (half_lt_self C.pos)).trans (C.source _)))).isClosed

theorem in_image {i y} (hy : y ∈ C.patch i) :
    (C.chart i).symm y ∈ ball (0:X) R ∧ C.chart i ((C.chart i).symm y) = y := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [(C.chart i).left_inv (C.source i hx)]
  exact ⟨hx,rfl⟩

theorem switch {i k x} (hx : x ∈ ball (0:X) R) (hy : C.chart i x ∈ C.patch k) :
    ∀ᶠ z in 𝓝 x, z ∈ ball (0:X) R ∧ C.Tr i k z ∈ ball (0:X) R ∧
      C.chart k (C.Tr i k z) = C.chart i z ∧ ContDiffAt ℝ ∞ (C.Tr i k) z := by
  filter_upwards [isOpen_ball.mem_nhds hx,(C.chart i).continuousAt (C.source i hx)
    |>.eventually ((C.patch_open k).mem_nhds hy)] with z a b
  exact ⟨a,(C.in_image b).1,(C.in_image b).2,C.transition _ _ _ a b⟩

theorem nhds (y : Y) : map (C.chart (site y)) (𝓝 0) = 𝓝 y := by
  rw [(C.chart _).map_nhds_eq (C.source _ (mem_ball_self C.pos)),C.center]

theorem continuous {f : Y → ℝ}
    (h : ∀ i x, x ∈ ball (0:X) R → ContinuousAt (f ∘ C.chart i) x) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  have d := h (site y) 0 (mem_ball_self C.pos)
  change Tendsto f (𝓝 y) (𝓝 (f y))
  rw [← C.nhds y,tendsto_map'_iff]
  simpa only [ContinuousAt,Function.comp_apply,C.center] using! d

end Cover
end Ricci5.Kummer.AxialGauge
