import Ricci5.KummerCylinderPerturb

/-! # Local Schauder compactness for a coupled system with varying coefficients -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {J : Type*} {q : I → Coeff J} {u : J → I → Field}

variable [Fintype J]

structure NormalSystem (l : Filter I) (T α : ℝ) (q : I → Coeff J) (z : Y) : Prop
    extends Normal l T α q z where
  drift : ∀ c d i, Controlled l T α (fun n => (q n).B c d i) z
  reaction : ∀ c d, Controlled l T α (fun n => (q n).D c d) z

omit [Fintype J] in
theorem NormalSystem.contract (p : NormalSystem l T α q z)
    (k : Fraction α) (a : RegularDecay l T α f z) (c d : J) :
    Decays l T α (fun n => (q n).contract c d (f n)) z := by
  apply Decays.add
  · exact (a.lower.interpolate a.low k.pos k.lt).decays.mul (p.reaction c d)
  exact Decays.total fun i =>
    ((a.first i).interpolate (a.gradient i) k.pos k.lt).decays.mul (p.drift c d i)

theorem NormalSystem.vanish (p : NormalSystem l T α q z) (t : 0 < T) (s : T ≤ 1)
    (k : Fraction α) (a : ∀ c, RegularDecay l T α (u c) z)
    (c : J) (d : Admissible l T (u c) z)
    (v : Decays l T α (fun n => (q n).act T (fun j => u j n) c) z) :
    Vanishing l T α (u c) z := by
  refine (a c).vanish t s k d p.toNormal ?_
  exact (v.add (Decays.total fun b => p.contract k (a b) c b)).congr
    (Eventually.of_forall fun _ => sub_add_cancel _ _)

end Ricci5.Cylinder
