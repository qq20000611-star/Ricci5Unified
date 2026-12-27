import Ricci5.KummerBalanceGradient
import Ricci5.KummerBalanceEvolution

/-! # Inverse diffusion jets follow from the product identity alone -/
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

namespace Product
variable (r : Product a g b dt B)
include r

omit [FiniteDimensional ℝ V] in
theorem apply_cov (i : Ix) (y : V) :
    (∑ j, (B i j).v * (cov a A g dt b (a.e j) y).op) =
    dt (b (a.l i)) y - flatLap a b g (b (a.l i)) y := by
  simp only [cov,mul_sub,Finset.sum_sub_distrib,flatLap,Finset.mul_sum]
  congr 1
  · exact r.read (dt.flip y) i
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    r.read ((g.dd (a.e j) (b (a.l j))).flip y) i

omit [FiniteDimensional ℝ V] in
theorem op (i j : Ix) : (B i j).op = operation a g b dt (b (a.l i)) (b (a.l j)) := by
  have e := congrArg HeatJet.Jet.op (r.inverse i (b (a.l j)))
  simp only [HeatJet.Jet.sum_op,HeatJet.Jet.mul_op,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,r.apply_cov,r.pair] at e
  rw [show (∑ k, (B i k).op * (cov a A g dt b (a.e k) (b (a.l j))).v) =
    (B i j).op from r.select (fun k => (B i k).op) j] at e
  unfold operation
  linear_combination e

omit [FiniteDimensional ℝ V] in
theorem record : Record a g b dt B := ⟨r.metric,r.symbol,r.value,r.diff,r.op⟩

theorem evolves (h : invertible A) (s : LinearAt a D)
    (e : ∀ x y, Kummer.Residual.residual a 1 f d g b dt w D x y = 0) :
    Evolve B (components a (w - traceConn a b f d))
      (rate a (D - traceRate a g b f d)) (lower B) :=
  r.record.of_residual h s e

end Product

end Ricci5.Balance
