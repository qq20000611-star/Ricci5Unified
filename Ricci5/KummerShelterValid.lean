import Ricci5.KummerShelterSmooth
import Ricci5.KummerShelterTransition

/-! # Control of the twisted sheet for all real auxiliary parameters -/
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

open Twisted
open Ribbon (flow pad push)

theorem valid (h : Band v) (k : 0 < flatNorm q) (η b : ℝ) :
    (modelAt η b).Sound v q := by
  refine ⟨Gain.regular (K:=fun z : ℝ × ℝ => modelAt z.1 z.2) (e:=(η,b)) (family h k η b),?_,Eventually.of_forall fun _ => Twisted.symmetric _ _ _⟩
  have a : modelAt η |b| = modelAt η b := by
    rcases le_total 0 b with l|l
    · rw [abs_of_nonneg l]
    rw [abs_of_nonpos l,even]
  rw [←a]
  exact Twisted.positive (p:=(v,η)) h (mul_nonneg (abs_nonneg _) h.pos.le) k

theorem mass (h : Band v) (k : 0 < flatNorm q) (η : ℝ) :
    0 < flatNorm (inverse η (v,q)) := by
  unfold inverse
  rwa [(stable h _).1]

theorem still (h : Band v) (k : 0 < flatNorm q) (η b : ℝ) :
    Still.Quiet (modelAt η b) Canvas.frame v q :=
  (quiet h (mass h k η) b).pull (covered h η b q) (valid h k η b)
    (sound h (mass h k η) b) (ContinuousLinearEquiv.refl ℝ C2) _

theorem vanish (h : Band u.value) (k : 0 < flatNorm q) (η : ℝ) (y z : Canvas.Room) :
    ((modelAt η 0).input u q).free Canvas.frame y z = 0 := by
  rw [(covered h η 0 q).free (valid h k η 0) (sound h (mass h k η) 0)
    (ContinuousLinearEquiv.refl ℝ C2) Canvas.frame Canvas.frame,zero h (mass h k η)]

end Ricci5.Shelter
