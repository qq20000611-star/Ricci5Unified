import Ricci5.KummerWeightedSample
import Ricci5.KummerCylinderForm

/-! # Stable ellipticity on a neighborhood of the entire observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

variable {J : Type} {q q' : I → Coeff J} {Q : Coeff J}

structure Spectrum (l : Filter I) (α : ℝ) (q : I → Coeff J) (Q : Coeff J) : Prop where
  control : ∀ {z : Y}, ‖z.2‖ < 2 → OperatorBound l 1 α q z
  limit : ∀ {z : Y}, ‖z.2‖ < 2 → OperatorLimit l 1 q Q z
  positive : ∀ {z : Y}, ‖z.2‖ < 2 → pos Q z

theorem Spectrum.congr (a : Spectrum l α q Q) (e : q =ᶠ[l] q') :
    Spectrum l α q' Q := by
  have h (z : Y) : ∀ᶠ v in joint l 1 z, q v.1 = q' v.1 := joint_fst.eventually e
  refine ⟨fun {z} m => ?_,fun {z} m => ?_,a.positive⟩
  · have d := a.control m
    constructor
    · exact fun i j => (d.symbol i j).congr ((h z).mono fun _ k => by rw [k])
    · exact fun c u i => (d.drift c u i).congr ((h z).mono fun _ k => by rw [k])
    exact fun c u => (d.reaction c u).congr ((h z).mono fun _ k => by rw [k])
  have d := a.limit m
  constructor
  · exact fun i j => (d.symbol i j).congr ((h z).mono fun _ k => by rw [k]) rfl
  · exact fun c u i => (d.drift c u i).congr ((h z).mono fun _ k => by rw [k]) rfl
  exact fun c u => (d.reaction c u).congr ((h z).mono fun _ k => by rw [k]) rfl

theorem within (m : z ∈ region b) : ‖z.2‖ < 2 :=
  lt_of_le_of_lt (mem_closedBall_zero_iff.mp m.2) (by norm_num)

end Ricci5.Optics
