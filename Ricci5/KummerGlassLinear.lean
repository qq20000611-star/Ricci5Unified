import Ricci5.KummerCylinderStretch

/-! # Linearity of the complete parabolic two-jet on its classical domain -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Glass

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder
variable {T α M N r s : ℝ} {z y : Y} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D D' : Set Y}
  {I : Type*} {p : Ultrafilter I} {f g : I → Field} {l : Filter I}

theorem scaled (h : Smooth T F z) (r : ℝ) : Smooth T (r • F) z :=
  (show Smooth T (fun _ => r) z from ⟨contDiffAt_const,differentiableWithinAt_const _⟩).mul h

theorem cases₂ (h : degree w ≤ 2) :
    w = [] ∨ (∃ i, w = [some i]) ∨ w = [none] ∨ ∃ i j, w = [some i,some j] := by
  rcases h.eq_or_lt with t|t
  · exact .inr (.inr (word_two t))
  rcases word_one (w:=w) (by omega) with t|t
  · exact .inl t
  exact .inr (.inl t)

theorem scale (h : Smooth T F z) (t : 0 < T) (m : z ∈ slab T) (d : degree w ≤ 2) (r : ℝ) :
    tower T (r • F) w z = r * tower T F w z := by
  have b : Smooth T (fun _ => r) z := ⟨contDiffAt_const,differentiableWithinAt_const _⟩
  have a (u : ℝ) (i : Ix) : ds i (fun _ => u) = 0 := by
    funext y
    simp [ds,show slice (fun _ => u) y.1 = (fun _ => u) from rfl]
  have c : rate T (fun _ => r) z = 0 := by simp [rate]
  change tower T ((fun _ => r) * F) w z = _
  rcases cases₂ d with rfl|⟨i,rfl⟩|rfl|⟨i,j,rfl⟩
  · rfl
  · simpa only [tower,a,Pi.zero_apply,zero_mul,zero_add] using b.ds_mul h i
  · simpa only [tower,c,zero_mul,zero_add] using b.rate_mul h t m
  have e : ds i (0 : Field) = 0 := a 0 i
  simpa only [tower,a,e,Pi.zero_apply,zero_mul,zero_add] using b.d2_mul h i j

theorem plus (h : Smooth T F z) (k : Smooth T G z) (t : 0 < T) (m : z ∈ slab T)
    (d : degree w ≤ 2) : tower T (F + G) w z = tower T F w z + tower T G w z := by
  rcases cases₂ d with rfl|⟨i,rfl⟩|rfl|⟨i,j,rfl⟩
  · rfl
  · exact h.ds_add k i
  · exact h.rate_add k t m
  exact h.d2_add k i j

theorem combine (h : Smooth T F z) (k : Smooth T G z) (t : 0 < T) (m : z ∈ slab T)
    (d : degree w ≤ 2) (r s : ℝ) :
    tower T (r • F + s • G) w z = r * tower T F w z + s * tower T G w z := by
  rw [plus (scaled h r) (scaled k s) t m d,scale h t m d,scale k t m d]

end Ricci5.Glass
