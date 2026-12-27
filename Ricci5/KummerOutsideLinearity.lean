import Ricci5.KummerOutsideRange
import Ricci5.KummerOutsideSample

/-! # Linearity of the realizable moment constraints and source class -/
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

variable {S : ℝ} {f : BaseMetric.Path} {V : Tensor}

theorem source_scale (h : Forcing T α U) (r : ℝ) : Forcing T α (r • U) := by
  intro a z m k c
  have e : a.take (r • U) c = fun y => r * a.take U c y := by
    funext y
    simp only [Site.take,Pi.smul_apply,map_smul,smul_eq_mul]
  rw [e]
  exact (Local.const _).mul (h _ _ m k c)

theorem source_add (h : Forcing T α U) (l : Forcing T α V) : Forcing T α (U+V) := by
  intro a z m k c
  have e : a.take (U + V) c = fun y => a.take U c y + a.take V c y := by
    funext y
    simp only [Site.take,Pi.add_apply,map_add]
  rw [e]
  exact (h _ _ m k c).add (l _ _ m k c)

theorem read_scale (S : ℝ) (f : BaseMetric.Path) (U : Tensor) (b : Tip) (t : ℝ)
    (y : Circle) (r : ℝ) :
    TestZone.read S f (r • U) b t y = r • TestZone.read S f U b t y := by
  rw [TestZone.read,CapRead.scale_field,Transverse.material_scale,TestZone.read,
    Recenter.pick,Recenter.pick]
  change Transverse.rotation _ _ = r • Transverse.rotation _ _
  rw [← map_smul]
  congr 1
  funext i
  simp only [Recenter.measure,← Transverse.read_profile,Transverse.Kernel.scale,Pi.smul_apply,smul_eq_mul]

theorem orth_add (d : Frozen.Strip S T α f) (h : Forcing T α U) (l : Forcing T α V)
    (p : TestZone.Orthogonal S T f U) (q : TestZone.Orthogonal S T f V) :
    TestZone.Orthogonal S T f (U+V) := by
  intro t m b y
  have e := TestZone.difference (d.source (source_add h l)) (d.source l) m b y
  rw [add_sub_cancel_right,p t m,q t m,sub_zero] at e
  exact e.symm

theorem orth_scale (p : TestZone.Orthogonal S T f U) (r : ℝ) :
    TestZone.Orthogonal S T f (r • U) := by
  intro t m b y
  rw [read_scale,p t m,smul_zero]

end Ricci5.Outside
