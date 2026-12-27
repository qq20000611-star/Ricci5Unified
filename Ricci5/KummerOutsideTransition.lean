import Ricci5.KummerOutsidePoint

/-! # Window transitions are affine with a constant transverse sign -/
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

variable (m : Reads A u x) (n : Reads B w y)
include m n

theorem jac {L : E →L[ℝ] E} (h : ∀ i, project (x+i) = project (y+L i)) :
    A.jac B (project x) = L := by
  have d : HasFDerivAt (fun z => w + L (z-u)) L u := by
    simpa using! (L.hasFDerivAt.comp u ((hasFDerivAt_id (𝕜:=ℝ) u).sub_const u)).const_add w
  have k : Tendsto (fun z => z-u) (𝓝 u) (𝓝 0) := by
    simpa using! (((continuous_id'.sub continuous_const) : Continuous (fun z => z-u)).continuousAt (x:=u)).tendsto
  have a : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.continuousAt (x:=0) |>.tendsto
  rw [Site.jac,m.chart]
  refine (d.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [k.eventually m.around,(a.comp k).eventually n.around] with z l r
  change B.chart (A.chart.symm z) = _
  have p := l.back
  rw [add_sub_cancel] at p
  rw [p,h]
  exact r.chart

theorem direct (e : foot x = foot y) (k : Circle.exp (x 0) = Circle.exp (y 0)) :
    A.jac B (project x) = ContinuousLinearMap.id ℝ E := by
  apply jac m n
  intro i
  apply project_eq
  · rw [foot_add,foot_add,e]; rfl
  simp only [PiLp.add_apply,ContinuousLinearMap.id_apply,Circle.exp_add,k]

theorem reverse (e : foot x = -foot y) (k : Circle.exp (x 0) = Circle.exp (y 0)) :
    A.jac B (project x) = reflection.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply jac m n
  intro i
  rw [← project_reflect (x+i)]
  apply project_eq
  · rw [foot_reflect,foot_add,foot_add,e,neg_add,neg_neg]
    change _ = _ + foot (reflect i)
    rw [foot_reflect]
  change Circle.exp (reflect (x+i) 0) = Circle.exp ((y+reflect i) 0)
  simp [reflectSign,Circle.exp_add,k]

end Ricci5.Outside
