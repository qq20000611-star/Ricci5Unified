import Ricci5.KummerLensTempo
import Ricci5.KummerProductAtlasNatural
import Ricci5.KummerB4CovScale

/-! # Parabolic scaling of the complete symmetric tensor two-jet -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Lens

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open ProductAtlas
open Kummer.Residual (Jet Sharp lich dilate_lich lich_scale)
open Spatial (unit)
variable {d : ℝ} {U W : J → Field} {c : J}

def inspectAll (d t r : ℝ) (x : E) (U : J → Field) (c : J) := inspect d t r x (U c)

theorem live_all (d t r : ℝ) (x : E) (U : J → Field) (z : Y) :
    live (inspectAll d t r x U) z = d • live U ((zoom t r x).act z) := rfl

theorem layers {V : J → Field} (q : ∀ j, Smooth T (V j) z)
    (h : ∀ j, Smooth S (U j) ((zoom t r x).act z))
    (e : V = inspectAll d t r x U) :
    layer V z = d • (layer U ((zoom t r x).act z)).dilate r := by
  subst V
  apply Prod.ext
  · change (layer _ _).val = (_ • _ : Jet Space5).val
    rw [layer_base,Jet.smul_val,Jet.dilate_val,layer_base,live_all]
    apply Spatial.ext
    intro i
    apply Spatial.ext
    intro j
    rw [build_unit,smul_apply,smul_apply,build_unit]
    rfl
  apply Prod.ext
  · change (layer _ _).d = (_ • _ : Jet Space5).d
    rw [Jet.smul_d,Jet.dilate_d]
    apply Spatial.ext
    intro i
    rw [layer_d q]
    apply Spatial.ext
    intro j
    apply Spatial.ext
    intro k
    simp only [smul_apply,smul_eq_mul,layer_d h,build_unit,inspectAll]
    rw [ds_zoom ((h _).space.differentiableAt (by simp))]
    ring
  change (layer _ _).dd = (_ • _ : Jet Space5).dd
  rw [Jet.smul_dd,Jet.dilate_dd]
  apply Spatial.ext
  intro i
  apply Spatial.ext
  intro j
  rw [layer_dd q]
  apply Spatial.ext
  intro k
  apply Spatial.ext
  intro m
  simp only [smul_apply,smul_eq_mul,layer_dd h,build_unit,inspectAll]
  rw [ds2_zoom (h _)]
  ring

end Ricci5.Lens
