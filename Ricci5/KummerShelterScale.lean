import Ricci5.KummerShelterSound
import Ricci5.KummerMagnifyInput
import Ricci5.KummerStillReflect
import Ricci5.KummerMarkBody

/-! # Exact parameter dilation of the cone operator -/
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

theorem matches_base (p : 0 < b) (v : Spin) (q : C2) :
    Magnify.Matches 1 b (base b) (base 1) v q := by
  refine ⟨one_pos,Eventually.of_forall fun z => ?_,Eventually.of_forall fun z w => ?_⟩
  · simp only [base,one_smul,one_mul,magnitude_scale _ p]
  simp only [base,one_smul,lift,bundle_apply,one_mul,magnitude_scale _ p,spin_scale _ _ p]

omit [FlatShape] in
theorem unit (G : Input C2) : G.dilate 1 = G := by
  simp [Input.dilate,Jet.dilate,Shift.dilate,Input.base,Input.fixed,Input.shift,
    Input.dt,Input.twist,Input.motion,Input.slope,Shift.β,Shift.d,Shift.dd]
  rfl

theorem compare (h : Band u.value) (k : 0 < flatNorm q) (p : 0 < b) :
    (base b).input u q = (base 1).input (b • u) q := by
  have d : Magnify.Related 1 b (b • u) u := by
    constructor <;> simp [Stroke.value,Stroke.slope,Stroke.bend,Stroke.speed]
  have l := (matches_base p u.value q).input d (sound h k b).regular
    (sound (h.rescale p) (by rwa [one_smul]) 1).regular
  rwa [one_smul,unit] at l

end Ricci5.Shelter
