import Ricci5.KummerBalanceRecord

/-! # Reading the jet of the cometric from an exact inverse product -/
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

def IsBasis (a : Frame V Ix) := ∀ i j, a.l i (a.e j) = if i=j then 1 else 0

def cov (a : Frame V Ix) (A : Square) (g : Jet V) (dt : Form V) (b : Sharp V)
    (x y : V) : HeatJet.Jet A :=
  ⟨g.val x y,fun k => g.d (a.e k) x y,dt x y - flatLap a b g x y⟩

structure Product (a : Frame V Ix) (g : Jet V) (b : Sharp V) (dt : Form V)
    {A : Square} (B : Ix → Ix → HeatJet.Jet A) : Prop where
  basis : IsBasis a
  metric : g.Metric b
  symbol : A = co a b
  inverse : ∀ i x, (∑ j, B i j * cov a A g dt b (a.e j) x) =
      (⟨a.l i x,0,0⟩ : HeatJet.Jet A)

namespace Product
variable (r : Product a g b dt B)
include r

omit [FiniteDimensional ℝ V] in
theorem select (F : Ix → ℝ) (j : Ix) :
    (∑ k, F k * g.val (a.e k) (b (a.l j))) = F j := by
  simp only [r.metric.base _ (b _),r.metric.right,r.basis _ _]
  simp

omit [FiniteDimensional ℝ V] in
theorem value (i j : Ix) : (B i j).v = A i j := by
  have t := congrArg HeatJet.Jet.v (r.inverse i (b (a.l j)))
  simp only [HeatJet.Jet.sum_v,HeatJet.Jet.mul_v,cov,r.select] at t
  exact t.trans (by rw [r.symbol]; rfl)

omit [FiniteDimensional ℝ V] in
theorem read (l : Dual V) (i : Ix) : (∑ k, (B i k).v * l (a.e k)) = l (b (a.l i)) := by
  simp_rw [r.value,show A i = components a (b (a.l i)) from r.symbol ▸ co_row r.metric a i]
  exact sample a _ _

omit [FiniteDimensional ℝ V] in
theorem diff (i j k : Ix) :
    (B i j).d k = -g.d (a.e k) (b (a.l i)) (b (a.l j)) := by
  have t := congrArg (fun J => HeatJet.Jet.d J k) (r.inverse i (b (a.l j)))
  simp only [HeatJet.Jet.sum_d,HeatJet.Jet.mul_d_apply,cov,Finset.sum_add_distrib,r.select,
    Pi.zero_apply,r.metric.first _ (a.e _) (b _),r.read] at t
  rw [r.metric.first _ (b (a.l j))] at t
  exact eq_neg_of_add_eq_zero_left t

end Product

end Ricci5.Balance
