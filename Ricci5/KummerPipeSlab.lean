import Ricci5.KummerPipeMaximum

/-! # Heat flow comparison starting at a finite or infinitely remote time -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pipe

open Kummer.AxisHeat Outer
open scoped RealInnerProductSpace
variable {z y : Y} {x : E} {a b c C r s t M T ε : ℝ} {F G H : Field} {i j : Ix}
    {P Q : ℝ → ℝ}

theorem Trial.compare (h : Trial T M F) (c : 0 ≤ C)
    (i : ∀ x, 0 < ‖off x‖ → F (0,x) ≤ C / ‖off x‖) (v : z ∈ side T) :
    F z ≤ C*flow z := by
  have a : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have e : Tendsto (fun ε => roof C ε z) (𝓝[>] 0) (𝓝 (C*flow z)) := by
    simpa [roof] using! (a.mul_const (drift z)).const_add (C * flow z)
  exact ge_of_tendsto e (eventually_mem_nhdsWithin.mono fun _ j => h.upper c i j v)

variable {b : Bool}

def area (b : Bool) (T : ℝ) :=
  {z : Y | z.1 < T ∧ (b = true → 0 ≤ z.1) ∧ 0 < ‖off z.2‖}

def inside (b : Bool) (T : ℝ) :=
  {z : Y | z.1 < T ∧ (b = true → 0 < z.1) ∧ 0 < ‖off z.2‖}

structure Limit (b : Bool) (T M : ℝ) (F : Field) : Prop where
  nn : 0 ≤ M
  growth : ∀ z ∈ area b T, |F z| ≤ M / ‖off z.2‖
  cont : ContinuousOn F (area b T)
  heat : ∀ z ∈ inside b T, Heated F z
  start : b = true → ∀ x, 0 < ‖off x‖ → F (0,x) = 0

theorem Limit.neg (h : Limit b T M F) : Limit b T M (-F) :=
  ⟨h.nn,fun z e => by simpa using! h.growth z e,h.cont.neg,
    fun _ e => (h.heat _ e).neg,fun e x v => by simp [h.start e x v]⟩

end Ricci5.Pipe
