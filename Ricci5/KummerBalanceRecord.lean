import Ricci5.KummerBalanceFrame

/-! # The principal heat jet of an inverse bilinear form -/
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

def operation (a : Frame V Ix) (g : Jet V) (b : Sharp V) (dt : Form V) (x y : V) :=
  -dt x y + flatLap a b g x y - 2 * tensor a b (slope g x) (slope g y)

structure Record (a : Frame V Ix) (g : Jet V) (b : Sharp V) (dt : Form V)
    {A : Square} (B : Ix → Ix → HeatJet.Jet A) : Prop where
  metric : g.Metric b
  symbol : A = co a b
  value : ∀ i j, (B i j).v = A i j
  diff : ∀ i j k, (B i j).d k = -g.d (a.e k) (b (a.l i)) (b (a.l j))
  op : ∀ i j, (B i j).op = operation a g b dt (b (a.l i)) (b (a.l j))

omit [FiniteDimensional ℝ V] in
theorem raise_eq (m : g.Metric b) (a : Frame V Ix) (P : Form V) (i j : Ix) :
    raise (co a b) (bilinear a P) i j = P (b (a.l i)) (b (a.l j)) := by
  rw [raise,co_row m a i,co_row m a j,evaluate]

omit [FiniteDimensional ℝ V] in
theorem contract (m : g.Metric b) (a : Frame V Ix) (P Q : Form V) :
    Bochner.inner (co a b) (bilinear a P) (bilinear a Q) = tensor a b P Q := by
  simp only [Bochner.inner,tracePair,raise_eq m,two_forms a m,bilinear]

omit [FiniteDimensional ℝ V] in
theorem sample (a : Frame V Ix) (l : Dual V) (v : V) :
    (∑ i, components a v i * l (a.e i)) = l v := by
  conv_rhs => rw [←a.expand v]
  simp only [components,map_sum,map_smul,smul_eq_mul]

omit [FiniteDimensional ℝ V] in
theorem against (a : Frame V Ix) (l : Dual V) (p : Row) (b : Sharp V) :
    (∑ i, l (b (a.l i)) * p i) = l (raised a b p) := by
  simp only [raised,dualize,map_sum,map_smul,smul_eq_mul,mul_comm]

end Ricci5.Balance
