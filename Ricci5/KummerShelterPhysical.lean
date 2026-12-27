import Ricci5.KummerShelterShell
import Ricci5.KummerCollarBackground

/-! # The physical flat-cover sheet and the differential of its moving marking -/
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

open Collar
variable {a : ℝ}

def actual (S : ℝ) : Sheet C2 :=
  ⟨fun p => metric S p.1 p.2,fun p => liftMap S p.1 p.2⟩

theorem actual_sound (h : Band v) (k : 0 < flatNorm q) (S : ℝ) :
    (actual S).Sound v q :=
  ⟨Collar.smooth (p₀:=(v,q)) (f:=Prod.fst) (A:=Prod.snd) h k contDiffAt_fst contDiffAt_snd S,
    Collar.positive h k _, Eventually.of_forall fun _ => Collar.symmetric _ _ _⟩

def turn (p : Pair) := go (guide p.1) p.2

omit [FlatShape] in
theorem turn_smooth (h : Band v) (q : C2) : ContDiffAt ℝ ∞ turn (v,q) :=
  Mark.go_smooth (p₀:=(v,q)) (f:=fun p => guide p.1) (A:=Prod.snd) (guide_band h)
    ((guide_smooth h).comp (v,q) contDiffAt_fst) contDiffAt_snd

omit [FlatShape] in
theorem turn_d (h : Band v) (q : C2) (w : Spin) (y : C2) :
    fderiv ℝ turn (v,q) (w,y) =
      arm (guide v) (fderiv ℝ guide v w) q + fderiv ℝ (go (guide v)) q y := by
  have d := (turn_smooth h q).differentiableAt (by simp)
  have l := d.hasFDerivAt.comp v
    ((hasFDerivAt_id (𝕜:=ℝ) v).prodMk (hasFDerivAt_const q v (𝕜:=ℝ)))
  have n := d.hasFDerivAt.comp q
    ((hasFDerivAt_const v q (𝕜:=ℝ)).prodMk (hasFDerivAt_id (𝕜:=ℝ) q))
  have j : DifferentiableAt ℝ (fun z => go z q) (guide v) :=
    (Mark.go_smooth (f:=id) (A:=fun _ => q) (guide_band h)
      contDiffAt_id contDiffAt_const).differentiableAt (by simp)
  have r := j.hasFDerivAt.comp v ((guide_smooth h).differentiableAt (by simp)).hasFDerivAt
  rw [show (w,y) = (w,(0:C2)) + (0,y) by simp,map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun (l.unique r) w)
    (DFunLike.congr_fun n.fderiv.symm y)

end Ricci5.Shelter
