import Ricci5.KummerBootstrapReciprocal

/-! # Differentiating rational expressions in the solution and its spatial jets -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bootstrap

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {P Q : Field → Prop} {n : ℕ} {i j : Ix}

structure Rule (D : Set Y) (P : Field → Prop) : Prop where
  const : ∀ c : ℝ, P (fun _ => c)
  add : ∀ {F G}, P F → P G → P (fun y => F y + G y)
  mul : ∀ {F G}, P F → P G → P (fun y => F y * G y)
  inv : ∀ {F}, P F → (∀ z ∈ D, F z ≠ 0) → P (fun y => (F y)⁻¹)
  congr : ∀ {F G}, P F → EqOn F G D → P G
  diff : ∀ {F}, P F → ∀ z ∈ D, SpatialAt F z

def lift (P : Field → Prop) (F : Field) := P F ∧ ∀ i, P (ds i F)

namespace Rule
variable (a : Rule D P)
include a

theorem neg (f : P F) : P (fun z => -F z) := by
  simpa using a.mul (a.const (-1)) f

theorem sub (f : P F) (g : P G) : P (fun z => F z - G z) := by
  simpa only [sub_eq_add_neg] using a.add f (a.neg g)

theorem total {I : Type*} [Fintype I] {f : I → Field}
    (q : ∀ i, P (f i)) : P (fun y => ∑ i, f i y) := by
  classical
  have r (L : Finset I) : P (fun y => ∑ i ∈ L, f i y) := by
    induction L using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact a.const 0
    | insert i L e h =>
      simp only [Finset.sum_insert e]; exact a.add (q i) h
  exact r _

theorem step (d : IsOpen D) : Rule D (lift P) := by
  refine ⟨fun c => ⟨a.const c,fun i => ?_⟩,
    fun {_ _} u v => ⟨a.add u.1 v.1,fun i => ?_⟩,
    fun {_ _} u v => ⟨a.mul u.1 v.1,fun i => ?_⟩,
    fun {_} u v => ⟨a.inv u.1 v,fun i => ?_⟩,
    fun {_ _} u v => ⟨a.congr u.1 v,fun i => ?_⟩,fun {_} u => a.diff u.1⟩
  · apply a.congr (a.const 0)
    intro z _
    simp [ds,show slice (fun _ => c) z.1 = (fun _ => c) from rfl]
  · exact a.congr (a.add (u.2 i) (v.2 i)) (fun z x =>
      (dx_add (a.diff u.1 z x) (a.diff v.1 z x) i).symm)
  · exact a.congr (a.add (a.mul (u.2 i) v.1) (a.mul u.1 (v.2 i))) (fun z x =>
      (dx_mul (a.diff u.1 z x) (a.diff v.1 z x) i).symm)
  · have j := a.inv u.1 v
    exact a.congr (a.neg (a.mul (a.mul (u.2 i) j) j)) (fun z x =>
      (ds_inv (a.diff u.1 z x) (v z x) i).symm)
  apply a.congr (u.2 i)
  intro z x
  exact (same_ds (v.eventuallyEq_of_mem (d.mem_nhds x)) i).eq_of_nhds

end Rule

def level (P : Field → Prop) : ℕ → Field → Prop
  | 0 => P
  | n+1 => lift (level P n)

theorem Rule.level (a : Rule D P) (d : IsOpen D) (n : ℕ) :
    Rule D (Bootstrap.level P n) := by
  induction n with
  | zero => exact a
  | succ n r => exact r.step d

end Ricci5.Bootstrap
