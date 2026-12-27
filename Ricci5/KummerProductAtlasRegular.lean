import Ricci5.KummerProductAtlasHolder
import Ricci5.KummerB4SmoothOperators

/-! # Metric two-jet regularity controls all lower order coefficients -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer.AxisHeat Kummer.Residual Spatial
open HeatGauge (eu eu_axis)

open AtlasHeat Parametrix
variable {g l : Jet Space5} {b : Sharp Space5} {x y : Space5}
  {U W : J → Field} {T α t : ℝ} {z : Y} {i j k : Ix} {c d : J}

variable {G : Geometry} {B : Raises}

theorem regular_lich (a : Mild T α G z) (d : Mild T α B z) (c : J)
    (l : Jet Space5) : Local T α (fun y => row (G y) (B y) c l) z := by
  let f (p : Jet Space5 × Sharp Space5) :=
    lich (standard 5) p.1 p.2 l (unit c.val.1) (unit c.val.2)
  have h : ContDiff ℝ 1 f := by unfold f; fun_prop
  exact ((a.prod d).comp h.contDiffAt).scalar

theorem regular_coefficients (a : Mild T α G z) (d : Mild T α B z) :
    AtlasHeat.Regular T α (coefficients G B) z := by
  refine ⟨?_,fun c i j => regular_lich a d c (testB i j),
    fun c i => regular_lich a d c (testD i)⟩
  intro i j
  let f (b : Sharp Space5) := ((standard 5).l j) (b ((standard 5).l i))
  have h : ContDiff ℝ 1 f := by unfold f; fun_prop
  exact (d.comp h.contDiffAt).scalar

theorem regular_operator (k : Fraction α) (m : z ∈ slab T)
    (h : ∀ c, Second T α (U c) z)
    (p : ∀ᶠ y in 𝓝[slab T] z, (sq (live U y)).PosDef) :
    AtlasHeat.Regular T α (operator U) z :=
  regular_coefficients (mild_layer k m h) (mild_raise k m h p)

end Ricci5.ProductAtlas
