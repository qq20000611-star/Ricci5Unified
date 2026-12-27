import Ricci5.KummerPunctureSlab

/-! # Line derivatives and the exterior equation on the cover -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Puncture

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder Outer
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

open AtlasHeat
variable {n m : ℕ} {c d a : ℝ}

variable {p : Ultrafilter I} {β : ℝ}

theorem line_space (h : SpatialAt F z) (i : Ix) : HasLineDerivAt ℝ F (ds i F z) z (dir (some i)) := by
  change HasDerivAt (fun t => F (line z (dir (some i)) t)) (ds i F z) 0
  simp_rw [space_line]
  exact spatial_direction h i

theorem Regular.line_time (h : Regular F z) : HasLineDerivAt ℝ F (tempo F z) z (dir none) := by
  change HasDerivAt (fun t => F (line z (dir none) t)) (tempo F z) 0
  simp_rw [time_line]
  have t := h.time.hasDerivAt.scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add z.1) (by simp)
  simpa only [Function.comp_def,one_smul] using! t

theorem Regular.curves (h : Regular F z) (i : Ix) :
    Curves (fun t => F (z.1,z.2+t • e i)) (ds i (ds i F) z) := by
  refine ⟨fun t => ds i F (z.1,z.2+t • e i),?_,spatial_direction (z:=z) (F:=ds i F)
    (dx_diff h.space i) i⟩
  have j : Tendsto (fun t : ℝ => z.2+t • e i) (𝓝 0) (𝓝 z.2) := by
    simpa using ((show Continuous (fun t : ℝ => z.2+t • e i) by fun_prop).continuousAt (x:=0)).tendsto
  filter_upwards [j.eventually (h.space.eventually (by simp))] with t b
  exact line_dx (f:=slice F z.1) (b.differentiableAt (by simp))

theorem Regular.forced (h : Regular F z) (e : deficit F z = G z) : Forced F G z := by
  refine ⟨fun i => ds i (ds i F) z,h.curves,?_⟩
  rw [←e,deficit,add_sub_cancel]
  exact h.time.hasDerivAt

end Ricci5.Puncture
