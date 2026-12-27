import Ricci5.KummerBalanceMatrix

/-! # First time and second space slots for fields with arbitrary finite-dimensional target -/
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

structure Data (V E : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  d : Lin V E
  dd : Bi V E
  t : E

namespace Data
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def take (u : Data V W) (a : Frame V Ix) (A : Square) (b : Sharp V) (l : Dual W) :
    HeatJet.Jet A :=
  ⟨l u.x,fun i => l (u.d (a.e i)),l u.t - ∑ i, l (u.dd (a.e i) (b (a.l i)))⟩

def project (l : Dual W) (x : V) : Dual (Lin V W) :=
  l.comp (ContinuousLinearMap.apply ℝ W x)

def apply (u : Data V (Lin V W)) (v : Data V V) : Data V W where
  x := u.x v.x
  d := slot i => u.d i v.x + u.x (v.d i)
  dd := slot2 i j => u.dd i j v.x + u.d i (v.d j) + u.d j (v.d i) + u.x (v.dd i j)
  t := u.t v.x + u.x v.t

def field (g : Jet V) (dt : Form V) : Data V (Form V) := ⟨g.val,g.d,g.dd,dt⟩

def fix (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (x : W) : Data V W :=
  ⟨x,0,0,0⟩

omit [FiniteDimensional ℝ V] in
theorem take_fix (x : W) (a : Frame V Ix) (A : Square) (b : Sharp V) (l : Dual W) :
    (fix V x).take a A b l = lit A (l x) := by
  simp only [take,fix,zero_apply,map_zero,Finset.sum_const_zero,sub_zero,lit,Pi.zero_def]

end Data

end Ricci5.Balance
