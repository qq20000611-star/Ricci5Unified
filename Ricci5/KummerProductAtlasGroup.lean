import Ricci5.KummerProductAtlasTwice
import Ricci5.KummerProductAtlasIntertwine
import Ricci5.KummerProductAtlasInverse

/-! # A canonical pullback action on global symmetric sections -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.ProductAtlas

open Kummer
open scoped Manifold
variable {x y : Circle} {t z w : ℝ}

open Kummer.AxisHeat
variable [FlatShape]

open AtlasHeat Parametrix

variable {T α : ℝ} {z : Y} {a b : Site} {p : ℝ × FiveManifold} {U W : Tensor}

def sign (g : G) := assign (turn g).toContinuousLinearMap

omit [FlatShape] in
theorem sign_comp (g h : G) (w : Fibre) : sign g (sign h w) = sign (g*h) w := by
  unfold sign
  rw [←assign_comp]
  exact congrArg (fun L => assign L w)
    (ContinuousLinearMap.ext (turn_comp g h))

open Site

def response (g : G) (x : FiveManifold) (a : Site) : Fibre →ₗ[ℝ] Fibre :=
  ((a.pick x).symm.toLinearMap.comp (sign g)).comp
    (((a.moved g).pick (travel g x)).toLinearMap)

theorem common (g : G) {x : FiveManifold} (m : x ∈ a.chart.source)
    (n : x ∈ b.chart.source) (w : Fibre) :
    a.pick x (response g x b w) = sign g ((a.moved g).pick (travel g x) w) := by
  change a.pick x ((b.pick x).symm (sign g ((b.moved g).pick (travel g x) w))) = _
  rw [pick_convert m n]
  have j := (matched g m).1
  have k := (matched g n).1
  have e : (a.moved g).pick (travel g x) w =
      assign ((a.moved g).jac (b.moved g) (travel g x))
        ((b.moved g).pick (travel g x) w) := by
    rw [←pick_convert j k,LinearEquiv.symm_apply_apply]
  rw [e,sign,←assign_comp,←assign_comp,equivariant g m n]

def act (g : G) : Module.End ℝ Tensor where
  toFun U p := response g p.2 (base p.2) (U (p.1,travel g p.2))
  map_add' U W := by ext p c; simp only [Pi.add_apply,map_add]
  map_smul' r U := by ext p c; simp only [Pi.smul_apply,map_smul,RingHom.id_apply]

theorem act_at (g : G) {x : FiveManifold} (m : x ∈ a.chart.source) (U : Tensor) (t : ℝ) :
    a.pick x (act g U (t,x)) =
      sign g ((a.moved g).pick (travel g x) (U (t,travel g x))) :=
  common g m (member_base x) _

theorem act_comp (g h : G) (U : Tensor) : act g (act h U) = act (g*h) U := by
  funext p
  obtain ⟨t,x⟩ := p
  have m := member_base x
  apply ((base x).pick x).injective
  rw [act_at g m,act_at h (matched g m).1,act_at _ m,sign_comp,travel_comp,moved_comp]

end Ricci5.ProductAtlas
