import Ricci5.KummerShelterQuiet
import Ricci5.KummerTwistedMetric

/-! # The connection in a normalized shell chart, smooth even at zero twist radius -/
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
abbrev Pair := Spin × C2

def forward (η : ℝ) (z : Pair) := wind (z.1,η) z.2
def inverse (η : ℝ) (z : Pair) := unwind (z.1,η) z.2

def pole (η b : ℝ) (z : Pair) : Spin →L[ℝ] C2 :=
  let u := pad (inverse η) z
  (fderiv ℝ (forward η) u).comp ((ContinuousLinearMap.id ℝ Spin).prod ((base b).lift u))

def modelAt (η b : ℝ) : Sheet C2 :=
  ⟨fun z => shell (b*magnitude z.1) (z.1,η) z.2,pole η b⟩

theorem pole_apply (η b : ℝ) (z : Pair) (w : Spin) :
    pole η b z w = fderiv ℝ (forward η) (pad (inverse η) z)
      (flow (base b) (pad (inverse η) z) w) := rfl

theorem regular_at (h : Band v) (η : ℝ) (q : C2) :
    ContDiffAt ℝ ∞ (inverse η) (v,q) ∧ ContDiffAt ℝ ∞ (forward η) (v,q) :=
  Twisted.regular (f:=fun z : Pair => (z.1,η)) (A:=Prod.snd) (l:=(v,q)) h
    (contDiffAt_fst.prodMk contDiffAt_const) contDiffAt_snd

theorem inverse_d (h : Band v) (η : ℝ) (q y : C2) :
    Ribbon.push (inverse η) (v,q) y = fderiv ℝ (unwind (v,η)) q y := by
  have l := ((regular_at h η q).1.differentiableAt (by simp)).hasFDerivAt.comp q
    ((hasFDerivAt_const v q (𝕜:=ℝ)).prodMk (hasFDerivAt_id (𝕜:=ℝ) q))
  exact (DFunLike.congr_fun l.fderiv y).symm

theorem even (η b : ℝ) : modelAt η (-b) = modelAt η b := by
  have m : (fun z : Pair => shell (-b*magnitude z.1) (z.1,η) z.2) =
      fun z => shell (b*magnitude z.1) (z.1,η) z.2 := by
    funext z
    rw [neg_mul,shell,shell,cone_even]
  have j : pole η (-b) = pole η b := by
    funext z
    apply ContinuousLinearMap.ext; intro w
    rw [pole_apply,pole_apply,base_even]
  simp only [modelAt,m,j]

end Ricci5.Shelter
