import Ricci5.KummerBalanceTransport

/-! # From the covariant five-dimensional residual to the inverse heat equation -/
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

namespace Record
variable (r : Record a g b dt B)
include r

theorem evolves (h : invertible A) (s : LinearAt a D)
    (e : ∀ x y, dt x y + reduced a g b x y - lie g w D x y = 0) :
    Evolve B (components a w) (rate a D) (lower B) := by
  intro p q
  have t (i j : Ix) := e (b (a.l i)) (b (a.l j))
  have l (i j : Ix) : HeatJet.Jet.act (components a w) (B i j) =
      -(g.val (D (b (a.l j))) (b (a.l i)) + g.val (D (b (a.l i))) (b (a.l j))) -
      2 * tensor a b (last g (b (a.l i))) (last g (b (a.l j))) := by
    rw [r.actual,r.metric.base (D (b (a.l j)))]
    specialize t i j
    unfold lie at t
    linear_combination -t
  have u (p q : Row) : form A (driftD (rate a D) p) q =
      form (fun i j => g.val (D (b (a.l j))) (b (a.l i))) p q := by
    rw [r.symbol,derivative_pair r.metric s]
  have z (F : Square) : form F q p = form (fun i j => F j i) p q := by
    rw [form,form,Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [u,u,z,r.reaction h]
  simp only [form,l,sub_mul,add_mul,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]

theorem of_residual (h : invertible A) (s : LinearAt a D)
    (e : ∀ x y, Kummer.Residual.residual a 1 f d g b dt w D x y = 0) :
    Evolve B (components a (w - traceConn a b f d))
      (rate a (D - traceRate a g b f d)) (lower B) := by
  apply r.evolves h (s.sub (linear_trace a g f b d))
  intro x y
  rw [←Balance.change]
  exact e _ _

end Record

end Ricci5.Balance
