import Ricci5.KummerOutsideTransition
import Ricci5.KummerProductAtlasParity

/-! # Deck reflection of mixed components and frame-independent reads -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p q : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

def parity (j : J) := Weighted.parity (odd j)

omit [FlatShape] in
theorem refl_sign (h : Fibre) (j : J) :
    assign reflection.toContinuousLinearEquiv.toContinuousLinearMap h j = parity j * h j := by
  have m : reflectSign j.val.1 * reflectSign j.val.2 = parity j := by
    by_cases x : j.val.1 = 0 <;> by_cases y : j.val.2 = 0 <;>
      simp [reflectSign,parity,Weighted.parity,odd,x,y]
  change value h (reflect (e j.val.1)) (reflect (e j.val.2)) = _
  rw [reflect_basis,reflect_basis,← m]
  have k := (value_e h j.val.1 j.val.2).trans (congrArg h (key_of j))
  simp only [value,map_smul,_root_.smul_apply,smul_eq_mul] at k ⊢
  rw [k]; ring

omit [FlatShape] in
theorem same_id (h : Fibre) : assign (ContinuousLinearMap.id ℝ E) h = h := by
  funext j
  exact (value_e h j.val.1 j.val.2).trans (congrArg h (key_of j))

theorem match_pick (m : Reads A u x) (n : Reads B w y)
    (e : foot x = foot y) (k : Circle.exp (x 0) = Circle.exp (y 0)) :
    A.pick (project x) = B.pick (project y) := by
  have l := project_eq e k
  have q := n.mem
  rw [←l] at q ⊢
  ext h : 1
  have d := Site.pick_convert m.mem q (B.pick (project x) h)
  rw [direct m n e k,LinearEquiv.symm_apply_apply,same_id] at d
  exact d

end Ricci5.Outside
