import Ricci5.KummerOutsideHeat
import Ricci5.KummerReadingFinite

/-! # Bounded representatives for arbitrary measured fields -/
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

variable {S : ℝ} {f : BaseMetric.Path} {c₀ : Collar.Fits S} {W : Tensor}
open Kummer.PeriodFrame (magnitude)
open ALE (Spin)

open Kummer.CanonicalForm Kummer.CapMetric CapRead
variable {q q' : C2} {d : Bool} {n₀ : ALE.Spin} {c₁ : Arc}

def close (x y : E) := foot x = foot y ∧ Circle.exp (x 0) = Circle.exp (y 0)

theorem close_add (m : close x y) (u : E) : close (x+u) (y+u) := by
  simp only [close,foot_add,PiLp.add_apply,Circle.exp_add,m.1,m.2,and_self]

theorem agree (m : close x y) (U : Tensor) (t : ℝ) (j : J) :
    component U j (t,x) = component U j (t,y) := by
  change (if 0 < ρ x then _ else (0:ℝ)) = (if 0 < ρ y then _ else _)
  have q := same_radius m.1
  rw [q]
  split
  · rename_i h
    change frame x (U (t,project x)) j = frame y (U (t,project y)) j
    rw [frame_pos (q.trans_gt h) h m.1 m.2,project_eq m.1 m.2]
  rfl

theorem reduce (x : E) : ∃ y ∈ Metric.closedBall (0:E) (2*Outer.physical.R), close x y := by
  let w := (2:ℝ)⁻¹ • x
  obtain ⟨v,h,m⟩ := Outer.physical.bounded w
  let y := (2:ℝ) • (w-v)
  have d : x-y = v+v := by
    unfold y
    rw [smul_sub,
      show (2:ℝ) • w = x from smul_inv_smul₀ (by norm_num) _,two_smul]
    abel
  have a := (equivalent (x:=x) (y:=y)).mp (by
    rw [d,←Outer.cell_periods Outer.aligned]; exact Outer.physical.Λ.add_mem h h)
  have l : -foot v = foot v := ((period v).mp (by
    rw [←Outer.cell_periods Outer.aligned]; exact h)).2
  refine ⟨y,?_,sub_eq_zero.mp ?_,a.1⟩
  · rw [Metric.mem_closedBall,dist_zero_right,show y = (2:ℝ) • (w-v) from rfl,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
    gcongr
  rw [←foot_sub,d,foot_add]
  exact neg_eq_iff_add_eq_zero.mp l

end Ricci5.Outside
