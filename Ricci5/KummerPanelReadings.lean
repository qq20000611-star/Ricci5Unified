import Ricci5.KummerPanelReply

/-! # Hölder source seminorms on rescaled compact coordinate cylinders -/
set_option maxHeartbeats 380000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Panel

open Kummer Kummer.AxisHeat Kummer.Main
open ProductAtlas AtlasHeat Parametrix
open AxialFamily Outside
variable [FlatShape] {s : Setup} {l t r T M : ℝ} {H : Setup.Triple}
  {U F : Tensor} {n : ℕ} {f : BaseMetric.Path}

open SliceHeat

namespace Stage
variable {i : Stage s} {v : Modes n} {D : Tensor}

open Weighted Cylinder
variable {K : Type}

structure Scope (i : Stage s) (K : Type) where
  read : K → Weighted.Reader FiveManifold J
  length : K → ℝ
  positive : ∀ k, 0 < length k
  smooth : ∀ U, RegularField i.T s.p.α U → ∀ k, ((read k).use U).SmoothOn
  finite : ∀ U, RegularField i.T s.p.α U → ∃ M, ∀ k, ((read k).use U).Bound s.p.α M

namespace Scope
variable (a : Scope i K)

def rescaled (F : Tensor) (k : K) (j : J) : Field :=
  (a.length k)^2 • (a.read k).view F j

def measures (F : Tensor) (M : ℝ) :=
  ∀ k j, Bdd (Weighted.region (a.read k).initial) (a.rescaled F k j) M ∧
    Osc (Weighted.region (a.read k).initial) (a.rescaled F k j) s.p.α M

def data (F : Tensor) (M : ℝ) := i.Source F ∧ a.measures F M

def bound (U : Tensor) (M : ℝ) :=
  ∀ k, ((a.read k).use U).Bound s.p.α M

theorem trivial : a.data 0 0 := by
  refine ⟨i.zero_source,fun k j => ?_⟩
  simp only [rescaled,map_zero,Pi.zero_apply,smul_zero]
  constructor
  · intro x _; simp
  · intro x _ y _ h _ _; simp

theorem scale (d : a.data F M) (r : ℝ) (p : 0 < r) : a.data (r • F) (r*M) := by
  refine ⟨d.1.scale r,fun k j => ?_⟩
  have e : a.rescaled (r • F) k j = r • a.rescaled F k j := by
    rw [rescaled,rescaled,map_smul,Pi.smul_apply,smul_comm]
  rw [e]
  constructor
  · intro x m
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left ((d.2 k j).1 x m) p.le
  intro x m y l s h q
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,←mul_sub,abs_mul,abs_of_pos p,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((d.2 k j).2 m l h q) p.le

end Scope

end Stage

end Ricci5.Panel
