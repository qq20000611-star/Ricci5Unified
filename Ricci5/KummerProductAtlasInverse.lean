import Ricci5.KummerProductAtlasSystem

/-! # Existence for product tensor heat on the full compact space -/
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

variable {F : Tensor}

def Evolves (T : ℝ) (U F W : Tensor) :=
  ∀ (a : Site) t x, t ∈ Icc 0 T → x ∈ a.chart.source →
    action U W a T t (a.chart x) = a.pick x (F (t,x))

theorem solves_iff (h : Admissible T α U) : h.atlas.Solves F W ↔
    RegularField T α W ∧ Evolves T U F W := by
  constructor
  · intro g
    refine ⟨(classical_iff h).mp g.regular,fun a t x m n => ?_⟩
    have j : (t,x) ∈ zone T FiveManifold := ⟨m,trivial⟩
    have k : (t,x) ∈ (localFrame U a).map.source := (localFrame U a).source.mpr n
    have e := g.equation _ (h.mem a) _ j k
    rw [local_op (h.atlas.classical g.regular (h.mem a) j k)] at e
    exact (a.pick x).symm_apply_eq.mp e
  rintro ⟨s,g⟩
  have l := (classical_iff h).mpr s
  refine ⟨l,?_⟩
  rintro _ ⟨a,rfl⟩ ⟨t,x⟩ m n
  rw [local_op (h.atlas.classical l (h.mem a) m n)]
  exact (a.pick x).symm_apply_eq.mpr (g a t x m.1 ((localFrame U a).source.mp n))

theorem inverse (k : Fraction α) (r : 0 < T) (h : RegularField T α U)
    (p : PositiveDefinite T U) (f : Forcing T α F) :
    ∃ W : Tensor, (∀ x, W (0,x) = 0) ∧ RegularField T α W ∧ Evolves T U F W := by
  have a := admissible k r h p
  obtain ⟨W,l,g⟩ := a.atlas.inverse a.compatible k r ((source_iff a).mpr f)
  exact ⟨W,l,(solves_iff a).mp g⟩

end Ricci5.ProductAtlas
