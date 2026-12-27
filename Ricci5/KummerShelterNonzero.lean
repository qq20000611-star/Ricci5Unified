import Ricci5.KummerShelterModel
import Ricci5.KummerShelterScale

/-! # Transfer of cancellations to all nonzero signed areas -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Shelter

open Kummer Kummer.Residual Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.EHBolt
open ALE (Spin)
open Pencil
open Mark
variable {v w : Spin} {x y q : C2} {u : Stroke} {b r t S η : ℝ} {d : Bool}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {A : E → C2} {f g : E → Spin} {c : E → ℝ}

variable [FlatShape]

theorem positive (h : Band v) (k : 0 < flatNorm q) (p : 0 < b) :
    Still.Quiet (base b) Canvas.frame v q := by
  have m := model (h.rescale p) k
  constructor
  · intro y z
    rw [compare (u:=Still.stop v) h k p]
    have e : b • Still.stop v = Still.stop (b • v) := by simp [Still.stop,Prod.smul_mk]
    rw [e]
    exact m.static y z
  intro u l t y
  subst v
  rw [compare h k p]
  exact m.mixed _ rfl (by change b • u.speed = 0; rw [t,smul_zero]) y

theorem nonzero (h : Band v) (k : 0 < flatNorm q) (p : b ≠ 0) :
    Still.Quiet (base b) Canvas.frame v q := by
  rw [←absolute b]
  exact positive h k (abs_pos.mpr p)

end Ricci5.Shelter
