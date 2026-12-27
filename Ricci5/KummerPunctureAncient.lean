import Ricci5.KummerPunctureRemove

/-! # The ancient heat test follows from the ordinary derivatives and weighted bounds -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Puncture

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder Outer
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

open AtlasHeat
variable {n m : ℕ} {c d a : ℝ}

variable {p : Ultrafilter I} {β : ℝ}

structure Bounds (F : Field) (z : Y) (M : ℝ) : Prop where
  value : |F z| ≤ M * (radius 0 z ^ 1)⁻¹
  first : ∀ i, |ds i F z| ≤ M * (radius 0 z ^ 2)⁻¹
  second : ∀ i, |ds i (ds i F) z| ≤ M * (radius 0 z ^ 3)⁻¹
  time : |tempo F z| ≤ M * (radius 0 z ^ 3)⁻¹

structure Solution (T : ℝ) (F : Field) : Prop where
  regular : ∀ z ∈ domain T, Regular F z
  heat : ∀ z ∈ domain T, deficit F z = 0
  growth : ∃ n : ℕ, ∃ M ≥ 0, ∀ z ∈ domain T, Bounds F z (M * size z ^ n)

namespace Solution
variable (data : Solution T F)
include data

def ancient : Ancient T (cut T F) where
  order := by
    obtain ⟨n,M,v,b⟩ := data.growth
    exact cut_order (fun _ m => (data.regular _ m).value) v (by decide : 1 ≤ 3)
      (n:=n) (fun z m => (b z m).value)
  time := cut T (tempo F)
  space i := cut T (ds i F)
  second i := cut T (ds i (ds i F))
  first_time := by
    obtain ⟨n,M,v,b⟩ := data.growth
    exact cut_order (fun _ m => (data.regular _ m).rate) v (le_refl 3)
      (n:=n) (fun z m => (b z m).time)
  first_space i := by
    obtain ⟨n,M,v,b⟩ := data.growth
    exact cut_order (fun _ m => (data.regular _ m).first i) v (by decide : 2 ≤ 3)
      (n:=n) (fun z m => (b z m).first i)
  next_space i := by
    obtain ⟨n,M,v,b⟩ := data.growth
    exact cut_order (fun _ m => (data.regular _ m).second i i) v (le_refl 3)
      (n:=n) (fun z m => (b z m).second i)
  dt := cut_derive fun z m => (data.regular z m).line_time
  dx i := cut_derive fun z m => line_space ((data.regular z m).space.differentiableAt (by simp)) i
  dxx i := cut_derive fun z m => line_space (F:=ds i F) (z:=z) (dx_diff (data.regular z m).space i) i
  equation y t p := by
    simp only [cut_zero t p]
    exact sub_eq_zero.mp (data.heat y ⟨t,p⟩)
  regular y t p := (data.regular y ⟨t,p⟩).value.congr_of_eventuallyEq (cut_eq ⟨t,p⟩)

theorem power (p₀ : 0 ≤ M) (v : 0 ≤ d) (e : 0 ≤ c+1)
    (b : ∀ z ∈ domain T, |F z| ≤ M * (d + gauge z)^(c+1) / radius 0 z) :
    Power (cut T F) d c M := by
  refine ⟨cut_measurable (fun z m => (data.regular z m).value),p₀,v,e,fun z k => ?_⟩
  by_cases u : z.1 < T
  · rw [cut_zero u k]; exact b z ⟨u,k⟩
  rw [cut,indicator_of_notMem (show z ∉ domain T from fun m => u m.1),abs_zero]
  have := Outer.gauge_nonneg z
  positivity

end Solution

end Ricci5.Puncture
