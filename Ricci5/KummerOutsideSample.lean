import Ricci5.KummerOutsideComponent
import Ricci5.KummerOutsideDrive
import Ricci5.KummerPunctureExclude

/-! # The finite-dimensional measurement uses exactly the terminal Liouville probes -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

open AtlasHeat Parametrix
open Outer (aligned angles drive pulse)
variable {α c : ℝ} {n : ℕ}

variable {v₀ : Modes n}

def magnify (a T r : ℝ) (z : Y) : Y := (T,axisPt a) + δ r z

omit [FlatShape] in
theorem magnify_time (a T r : ℝ) (z : Y) : (magnify a T r z).1 = T+r^2*z.1 := rfl

omit [FlatShape] in
theorem magnify_space (a T r : ℝ) (z : Y) : (magnify a T r z).2 = axisPt a + r • z.2 := rfl

omit [FlatShape] in
theorem magnify_invert (a T r : ℝ) (z : Y) :
    magnify a T r (inversion.apply z) = inversion.apply (magnify a T r z) := by
  rw [invert_apply,invert_apply]
  refine Prod.ext rfl ?_
  change axisPt a + r • reflect z.2 = reflect (axisPt a + r • z.2)
  rw [← reflection_apply (axisPt _ + _),map_add,map_smul,reflection_apply,reflect_axis,reflection_apply]

def sample (a T r : ℝ) (n : ℕ) : Tensor →ₗ[ℝ] Modes n where
  toFun U j i := component U j (magnify a T r (-2,(Outer.testPoints n (parity j) i).val))
  map_add' U V := by funext j i; simp
  map_smul' s U := by funext j i; simp

def zoom (U : Tensor) (j : J) (a T r d : ℝ) (z : Y) :=
  d * component U j (magnify a T r z)

theorem flip (U : Tensor) (j : J) (a T r d : ℝ) :
    Transforms inversion (parity j) (zoom U j a T r d) := by
  intro z
  rw [zoom,zoom,magnify_invert,component_flip U j]
  ring

theorem sampled (k : sample a T r n U = 0) (j : J) (d : ℝ) (i : Outer.Key n (parity j)) :
    zoom U j a T r d (-2,(Outer.testPoints n (parity j) i).val) = 0 := by
  change d * sample a T r n U j i = _
  rw [k]
  exact mul_zero _

end Ricci5.Outside
