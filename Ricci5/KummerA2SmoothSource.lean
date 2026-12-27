import Ricci5.KummerA2Regular

/-! # Commuting one genuine spatial source derivative through every heat packet -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Refined (T a M : ℝ) (F : Field) (G : Ix → Field) : Prop where
  base : Rough T a (6*M) F
  grad : ∀ i, Rough T a M (G i)
  along : ∀ i, Along (some i) F (G i)
  time : Tick (slab T) F (1+a) M

variable {T a M B : ℝ} {F : Field} {G : Ix → Field}

theorem Regular.refined (f : Regular T a M F G) :
    Refined T a M (extend T F) (fun i => extend T (G i)) := by
  refine ⟨f.rough,f.diff,f.extended,?_⟩
  intro z x y l h r j e
  rw [ext_eq F x,ext_eq F l]
  exact f.tick x l r j e

namespace Refined
variable (f : Refined T a M F G) (d : 0 < B)
include f
theorem frac : Fraction a := f.base.frac
theorem nn : 0 ≤ M := (f.grad 0).nn

include d
theorem outer (i : Ix) (w : Word) :
    potential B F (some i::w) = potential B (G i) w := by
  funext z
  exact tsum_congr fun n => congrFun
    (piece_transfer (scale_pos d n) f.base.data (f.grad i).data (f.along i) w) _

theorem inner (i : Ix) (w : Word) :
    potential B F (w++[some i]) = potential B (G i) w := by
  funext z
  exact tsum_congr fun n => congrFun
    (piece_last (scale_pos d n) f.base.data (f.grad i).data (f.along i) w) _

theorem hessian_along (i j : Ix) :
    Along (some i) (potential B F (second j)) (potential B (G i) (second j)) := by
  rw [←f.outer d i (second j)]
  have l := f.grad i
  have s := second_space j
  have t := l.rate s (by simp)
  rw [order_eq (degree_second j)] at t
  apply series_along (C:=kernelCost*M) d (heat_coherent f.base.data)
    (f.base.spaceSum d s (by simp)) _ l.frac.pos
  intro b p z
  simp only [heatPart,piece_transfer p f.base.data l.data (f.along i)]
  exact t b p z

theorem velocity_along (i : Ix) :
    Along (some i) (velocity B F) (velocity B (G i)) := by
  intro z
  exact (f.along i z).add (HasDerivAt.fun_sum
    (A:=fun j t => potential B F (second j) (line z (dir (some i)) t))
    (fun j _ => f.hessian_along d i j z))

theorem velocity_time : Tick (slab T) (velocity B F) (1+a) (roughCost B a*M) := by
  have u (i : Ix) : Tick (slab T) (potential B F (second i)) (1+a) (basicCost B a*M) := by
    rw [second,f.outer d i [some i]]
    exact ((f.grad i).partial_time d (.head i []) rfl).restrict (subset_univ _)
  rw [roughCost,add_mul,one_mul,mul_assoc]
  exact f.time.add (tick_sum u)
end Refined

end Ricci5.Kummer.AxisHeat
