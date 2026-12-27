import Ricci5.KummerLensLayer

/-! # Dilation covariance of the tensor heat equation in physical and normalized clocks -/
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

theorem layer_zoom (h : ∀ j, Smooth S (U j) ((zoom t r x).act z))
    (b : (zoom t r x).Inside T S z) (d : ℝ) :
    layer (inspectAll d t r x U) z = d • (layer U ((zoom t r x).act z)).dilate r :=
  layers (fun j => inspect_smooth (h j) b d) h rfl

theorem scale_heat (h : ∀ j, Smooth S (U j) ((zoom t r x).act z))
    (k : ∀ j, Smooth S (W j) ((zoom t r x).act z))
    (b : (zoom t r x).Inside T S z) (p : 0 < T) (m : z ∈ slab T) (d : ℝ) (c : J) :
    heat T (inspectAll d t r x U) (layer (inspectAll 1 t r x W))
        (raise (inspectAll 1 t r x W)) z c =
      d*r^2 * heat S U (layer W) (raise W) ((zoom t r x).act z) c := by
  have e : raise (inspectAll 1 t r x W) z = raise W ((zoom t r x).act z) := by
    rw [ProductAtlas.raise,live_all,one_smul,ProductAtlas.raise]
  simp only [ProductAtlas.heat,Pi.sub_apply,timeRate]
  rw [show rate T (inspectAll d t r x U c) z = _ from inspect_rate (h c) b p m d]
  rw [layer_zoom h b,layer_zoom k b,one_smul,e]
  change _ - lich (Spatial.standard 5) _ _ (d • _) (unit c.val.1) (unit c.val.2) =
    _ * (_ - lich (Spatial.standard 5) _ _ _ (unit c.val.1) (unit c.val.2))
  rw [lich_scale,dilate_lich]
  ring

theorem scale_act (h : ∀ j, Smooth S (U j) ((zoom t r x).act z))
    (k : ∀ j, Smooth S (W j) ((zoom t r x).act z))
    (b : (zoom t r x).Inside T S z) (p : 0 < T) (m : z ∈ slab T) (d : ℝ) (c : J) :
    (operator (inspectAll 1 t r x W)).act T (inspectAll d t r x U) c z =
      d*r^2 * heat S U (layer W) (raise W) ((zoom t r x).act z) c := by
  refine Eq.trans ?_ (scale_heat h k b p m d c)
  exact congrFun (heat_op _ _ (fun j => inspect_smooth (h j) b d)) c

end Ricci5.Lens
