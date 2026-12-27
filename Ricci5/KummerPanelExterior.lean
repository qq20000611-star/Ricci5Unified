import Ricci5.KummerPanelObserve
import Ricci5.KummerOutsideHeat

/-! # The true equation of each normalized field away from cap feedback -/
set_option maxHeartbeats 380000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Panel

open Kummer Kummer.AxisHeat Kummer.Main
open ProductAtlas AtlasHeat Parametrix
open AxialFamily Outside
variable [FlatShape] {s : Setup} {l t r T M : ℝ} {H : Setup.Triple}
  {U F : Tensor} {n : ℕ} {f : BaseMetric.Path}

open SliceHeat

namespace Stage
variable {i : Stage s} {v : Modes n} {D : Tensor}

variable {x : E} {j : J}

def localMetric (i : Stage s) (t : ℝ) (x : E) :=
  component (Frozen.model AxialFamily.fits (i.path t (project x).2))

def law (i : Stage s) (U : Tensor) (t : ℝ) (x : E) :=
  heat i.T (component U) (layer (i.localMetric t x)) (raise (i.localMetric t x)) (t,x)

theorem Reply.law (h : i.Reply F v U) (m : t ∈ Icc 0 i.T) (q : 0 < Outside.ρ x) :
    i.law U t x = frame x ((F+i.pulse n v+CapWrite.reaction AxialFamily.fits i.path i.T U)
      (t,project x)) := by
  obtain ⟨A,u,k⟩ := reader q
  have p := h.localEquation A m k.mem
  rw [k.chart] at p
  exact (k.heat_eq (Frozen.admissible AxialFamily.fits (i.valid.ready.band _ _) s.p.holder
    i.cut.pos) h.regular m).trans (by rw [p,k.frame_eq])

theorem Reply.silent (h : i.Reply F v U) (m : t ∈ Icc 0 i.T)
    (q : 6*Mark.scale (i.path t (project x).2) ≤ Outside.ρ x) (j : J) :
    i.law U t x j = component F j (t,x) +
      Outside.gate (Outside.width s i.l) x * base s.z (duration s) v j (t,x) := by
  have b := i.valid.ready.band t (project x).2
  have d := lt_of_lt_of_le (mul_pos (by norm_num) b.scale_pos) q
  rw [h.law m d,Pi.add_apply,CapWrite.reaction,no_feedback AxialFamily.fits b q,add_zero,
    Pi.add_apply,map_add,Pi.add_apply,component_eq (z:=(t,x)) d,←view _ _ _ v d]
  rfl

end Stage

end Ricci5.Panel
