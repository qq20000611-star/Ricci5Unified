import Ricci5.KummerBalanceReduced
import Ricci5.KummerBochnerMoving

/-! # Coordinates for raising and lowering diffusion jets -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Balance

open Kummer.Residual Kummer.AxisHeat
open HeatJet (Row Square form)
open Bochner hiding christ
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g f : Jet V} {b d : Sharp V} {dt : Form V} {A : Square}
  {a : Frame V Ix} {B : Ix → Ix → HeatJet.Jet A} {p q : Row} {i j k : Ix} {w : V} {D : V → V}

def dualize (a : Frame V Ix) (p : Row) := ∑ i, p i • a.l i

def components (a : Frame V Ix) (w : V) : Row := fun i => a.l i w

def bilinear (a : Frame V Ix) (F : Form V) : Square := fun i j => F (a.e i) (a.e j)

def co (a : Frame V Ix) (b : Sharp V) : Square := fun i j => a.l i (b (a.l j))

def raised (a : Frame V Ix) (b : Sharp V) (p : Row) := b (dualize a p)

omit [FiniteDimensional ℝ V] in
theorem evaluate (a : Frame V Ix) (P : Form V) (u v : V) :
    form (bilinear a P) (components a u) (components a v) = P u v := by
  conv_rhs => rw [←a.expand u,←a.expand v]
  simp only [bilinear,components,form,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [FiniteDimensional ℝ V] in
theorem grad_eq (a : Frame V Ix) (b : Sharp V) (p : Row) :
    gradient (co a b) p = components a (raised a b p) := by
  ext i
  simp only [components,raised,dualize,gradient,co,map_sum,map_smul,smul_eq_mul,mul_comm]

omit [FiniteDimensional ℝ V] in
theorem form_co (a : Frame V Ix) (b : Sharp V) (p q : Row) :
    form (co a b) p q = dualize a p (raised a b q) := by
  simp only [raised,co,form,dualize,sum_apply,smul_apply,map_smul,map_sum,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [FiniteDimensional ℝ V] in
theorem co_symm (m : g.Metric b) (a : Frame V Ix) : Symm (co a b) :=
  fun _ _ => m.dual _ _

omit [FiniteDimensional ℝ V] in
theorem co_row (m : g.Metric b) (a : Frame V Ix) (i : Ix) :
    co a b i = components a (b (a.l i)) := funext (fun _ => m.dual _ _)

end Ricci5.Balance
