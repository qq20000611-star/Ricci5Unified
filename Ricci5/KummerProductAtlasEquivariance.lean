import Ricci5.KummerProductAtlasSolvable

/-! # Heat with an equivariant order-one correction -/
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

open SliceHeat
variable {F : Tensor} {g : G} {R : Tensor → Tensor}

def Symmetric (U : Tensor) := ∀ g, act g U = U

def Respects (T α : ℝ) (R : Tensor → Tensor) :=
  ∀ W, RegularField T α W → ∀ g, EqOn (act g (R W)) (R (act g W)) (zone T FiveManifold)

theorem symmetric_iff : Symmetric U ↔ U ∈ invariant act := Iff.rfl

theorem equivariance (h : Admissible T α U) (k : Fraction α)
    (v : Symmetric U) (e : Respects T α R) : Equivariant h.atlas.atlas R act := by
  refine ⟨act_comp,?_⟩
  intro W F d g
  obtain ⟨m,s,t⟩ := (equation_iff h k).mp d
  refine (equation_iff h k).mpr ⟨?_,s.act k h.time g,?_⟩
  · intro x
    change response _ _ _ (W (0,_)) = 0
    rw [m,map_zero]
  intro a r x j b
  have q := t.act h k (v g) s a r x j b
  rw [map_add,Pi.add_apply,e W s g (show (r,x) ∈ zone T FiveManifold from ⟨j,trivial⟩)] at q
  exact q

end Ricci5.ProductAtlas
