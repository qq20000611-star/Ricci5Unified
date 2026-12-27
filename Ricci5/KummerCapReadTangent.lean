import Ricci5.KummerCapReadDerivative

/-! # Affine compatibility and angular periodicity of the true derivative -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

variable [FlatShape] {W V U : Tensor} {P : FiveManifold}

variable {H H' : View} {D : Data}

open Kummer.Residual (evald)
namespace Model
variable (h : Model T S b D H) (u : Spatial T D) (m : t ∈ Icc 0 T)
include h u m

theorem match_slope (e : ∀ r, BoltFrame.Match (H t r)) (r : ℝ) :
    BoltFrame.Match (slope H t r) := by
  intro p k v w
  have g := evald (evald (h.derivative u m r true (affineChange p))
    (fderiv ℂ affineChange p v)) (fderiv ℂ affineChange p w)
  exact (g.congr_of_eventuallyEq (Eventually.of_forall (fun s => (e s p k v w).symm))).unique
    (evald (evald (h.derivative u m r false p) v) w)

theorem periodic_slope (e : ∀ r s, Circle.exp r = Circle.exp s → H t r = H t s)
    (q : Circle.exp r = Circle.exp s) : slope H t r = slope H t s := by
  funext d p
  have v := (h.derivative u m r d p).scomp_of_eq s ((hasDerivAt_id' s).add_const (r-s))
    (by ring)
  have a : ∀ y, H t (y+(r-s)) d p = H t y d p := by
    intro y
    rw [e (y+(r-s)) y]
    rw [Circle.exp_add,Circle.exp_sub,q,div_self',mul_one]
  simp only [Function.comp_def,one_smul] at v
  exact (v.congr_of_eventuallyEq (Eventually.of_forall fun y => (a y).symm)).unique
    (h.derivative u m s d p)
end Model

end Ricci5.CapRead
