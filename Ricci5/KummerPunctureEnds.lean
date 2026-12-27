import Ricci5.KummerPunctureAncient

/-! # The three noncompact flat limits in untruncated coordinates -/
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

@[simp] theorem flip_radius (z : Y) : radius 0 (inversion.apply z) = radius 0 z := by
  have h : off (reflect z.2) = -off z.2 := by
    ext i
    simp [reflectSign]
  simp [radius,h]

theorem flip (b : ∀ z ∈ domain T, F (inversion.apply z) = s * F z) :
    Transforms inversion s (cut T F) := by
  intro z
  have e : inversion.apply z ∈ domain T ↔ z ∈ domain T :=
    and_congr Iff.rfl (by rw [flip_radius])
  by_cases m : z ∈ domain T
  · rw [cut,indicator_of_mem (e.mpr m),indicator_of_mem m,b z m]
  rw [cut,indicator_of_notMem (mt e.mp m),indicator_of_notMem m,mul_zero]

def Rate (T d c M : ℝ) (F : Field) :=
  ∀ z ∈ domain T, |F z| ≤ M * (d + Outer.gauge z)^(c+1) / radius 0 z

theorem Solution.neck (w : Solution T F) (p₀ : 0 ≤ M) (a : Rate T 0 (-1) M F)
    (b : z ∈ domain T) : F z = 0 := by
  have t := w.power p₀ le_rfl (by norm_num : (0:ℝ) ≤ -1+1) a
  have j := w.ancient.high t b.1.le (w:=[]) (by simp)
  rwa [lift_value,w.ancient.identity b.1 b.2 one_pos,cut_zero b.1 b.2] at j

theorem Solution.middle (w : Solution 0 F) (p₀ : 0 ≤ M) (v : (n:ℝ) < c) (h : c < n+1)
    (a : Rate 0 0 c M F) (b : z ∈ domain 0) : F z = 0 := by
  have t := w.power p₀ le_rfl (by linarith [(Nat.cast_nonneg (α:=ℝ) n)] : 0 ≤ c+1) a
  have j := punctured w.ancient t v h b.1 b.2
  rwa [cut_zero b.1 b.2] at j

theorem Solution.last (w : Solution (-1) F) (p₀ : 0 ≤ M) (v : 0 ≤ d)
    (e : 0 ≤ c+1) (a : Rate (-1) d c M F) (h : c < n+1)
    (j : ∀ z ∈ domain (-1), F (inversion.apply z) = s * F z)
    (o : ∀ i, F (-2,(testPoints n s i).val) = 0) (b : z ∈ domain (-1)) : F z = 0 := by
  rw [←cut_zero (F:=F) b.1 b.2]
  refine last_scale w.ancient (w.power p₀ v e a) h (flip j) ?_ b.1 b.2
  intro i
  rw [cut_zero (by norm_num) (testPoints n s i).property,o]

end Ricci5.Puncture
