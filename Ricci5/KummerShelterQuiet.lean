import Ricci5.KummerShelterGauge
import Ricci5.KummerShelterNonzero

/-! # The full cone satisfies both transverse cancellation conditions -/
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

theorem quiet (h : Band v) (k : 0 < flatNorm q) (b : ℝ) :
    Still.Quiet (base b) Canvas.frame v q := by
  by_cases r : b = 0
  · subst b
    constructor
    · exact fun y z => zero (u:=Still.stop v) h k y z
    intro u l _ y
    subst v
    exact zero h k _ _
  exact nonzero h k r

end Ricci5.Shelter
