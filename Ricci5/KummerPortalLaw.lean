import Ricci5.KummerCanvasOutput
import Ricci5.KummerMagnifyInput

/-! # A local formula for the source and its invariance under chart transfer -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Portal

open Kummer Kummer.CanonicalForm Kummer.AxisHeat Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Pencil (Sheet Stroke)
open Canvas (Room sample decode)
open BaseMetric (height lateral)
variable {T S t u r s c l M : ℝ} {z : Y} {x : E} {v w : Stroke} {a : Spin}
    {H K : Sheet C2} {b : Tip} {d : Bool} {p q : C2} {V W R F : J → Field}
    {h : Jet Room}

structure Law (T : ℝ) (H : Sheet C2) (v : Stroke) (V W : J → Field) (z : Y) : Prop
    extends Canvas.Ready T H v V z where
  formula : live W z = Canvas.output H v V z

theorem Law.read (g : Law T H v V W z) :
    decode (live W z) = (H.input v (lateral z.2)).source Canvas.frame (sample V z) :=
  (congrArg decode g.formula).trans g.toReady.value

theorem Law.pull {τ : Transition x} {ψ : C2 → C2}
    (g : Law T K v R F (t,τ.φ x)) (m : H.Sound v.value (lateral x))
    (e : Canvas.Bridge τ 1 ψ) (k : Mount.Fits H K ψ v.value (lateral x))
    (j : τ.Transports V R) (a₀ : τ.Transports W F)
    (s : ∀ c, Smooth T (V c) (t,x)) : Law T H v V W (t,x) := by
  have i := e.positive j k m.regular g.sound.regular g.pos
  rw [Mount.turn_one] at i
  have n : Canvas.Ready T H v V (t,x) := ⟨m,s,i⟩
  refine ⟨n,?_⟩
  have r := e.output_eq j k (by rwa [Mount.turn_one]) g.toReady
  rw [Mount.turn_one] at r
  have l := a₀.self_of_nhds t
  rw [←τ.jac] at l
  rw [l,g.formula,r]

end Ricci5.Portal
