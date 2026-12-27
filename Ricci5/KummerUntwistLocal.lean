import Ricci5.KummerUntwistRegular

/-! # Static coordinate invariance at arbitrary real times -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Untwist

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder
open Twisted (Rotation wind unwind)
open BaseMetric (lateral height)
open Outer (off)
variable [FlatShape] {P : Rotation} {x y : E} {z : Y} {j : J} {r t M T : ℝ} {b : Bool}
  {U W : J → Field} {q : C2} {f : C2 → C2}

def static (f : E → Fibre) (j : J) (z : Y) := f z.2 j
def slide (U : J → Field) (z : Y) (j : J) := Puncture.window z (U j)

omit [FlatShape] in
theorem regular_static {A : E → Fibre} (d : ContDiffAt ℝ ∞ A z.2) (j : J) :
    Smooth T (static A j) z :=
  ⟨((contDiffAt_pi.mp d) j).of_le (by simp),differentiableWithinAt_const (A z.2 j)⟩

omit [FlatShape] in
theorem action {A : E → Fibre} (q : (ProductAtlas.sq (A z.2)).PosDef)
    (d : ∀ j, Classical (U j) z) (j : J) :
    Horizon.eval (Horizon.pair A z.2) U j z =
      ProductAtlas.heat 1 (slide U z) (layer (static A)) (ProductAtlas.raise (static A))
        (Puncture.mark z) j := by
  have e := Horizon.read_pair (x:=z.2) (U:=static A) (t:=(Puncture.mark z).1)
    (f:=A) EventuallyEq.rfl q
  rw [←Survey.eval,e]
  exact Horizon.eval_eq (layer (static A)) (ProductAtlas.raise (static A)) (Puncture.marked z)
    (U:=slide U z) (fun i => (d i).mark) j

omit [FlatShape] in
theorem translate {r : Transition x} (u : r.Transports U W) (t : ℝ) :
    r.Transports (slide U (t,x)) (slide W (r.map t)) := by
  filter_upwards [u] with y h s
  exact h (s + Puncture.bias (t,x))

end Ricci5.Untwist
