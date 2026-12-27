import Ricci5.KummerUntwistLocal

/-! # Covariance of the limiting tensor equation under a static chart transition -/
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

omit [FlatShape] in
theorem natural {r : Transition x} {A B : E → Fibre} (d : r.Transports U W)
    (g : r.Transports (static A) (static B))
    (p : (ProductAtlas.sq (A x)).PosDef) (q : (ProductAtlas.sq (B (r.φ x))).PosDef)
    (s : ContDiffAt ℝ ∞ A x) (l : ContDiffAt ℝ ∞ B (r.φ x))
    (a : ∀ j, Classical (U j) (t,x)) (b : ∀ j, Classical (W j) (r.map t))
    (h : ∀ j, Horizon.eval (Horizon.pair B (r.φ x)) W j (r.map t) = 0) (j : J) :
    Horizon.eval (Horizon.pair A x) U j (t,x) = 0 := by
  let z : Y := (t,x)
  let u := Puncture.mark z
  have v : ∀ i, Smooth 1 (static A i) u := regular_static s
  have w : ∀ i, Smooth 1 (static B i) (r.map u.1) := regular_static l
  have k := (translate d t).heat_eq one_pos (Puncture.in_slab z)
    (fun i => (a i).mark) (fun i => (b i).mark)
    (g.jet v w) (layer_metric v p) (layer_metric w q)
  have n : ProductAtlas.heat 1 (slide W (r.map t)) (layer (static B)) (ProductAtlas.raise (static B))
      (r.map u.1) = 0 :=
    funext fun i => (action (A:=B) (z:=r.map t) q b i).symm.trans (h i)
  rw [n,map_zero] at k
  exact (action (A:=A) (z:=z) p a j).trans (congrFun k j)

end Ricci5.Untwist
