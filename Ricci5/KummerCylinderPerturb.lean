import Ricci5.KummerCylinderInterpolate

/-! # Freezing a varying parabolic operator at the selected point -/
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

structure RegularDecay (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) : Prop where
  lower : Fades l T f z
  first : ∀ i, Fades l T (fun n => ds i (f n)) z
  second : ∀ i j, Fades l T (fun n => ds i (ds j (f n))) z
  low : Controlled l T 1 f z
  gradient : ∀ i, Controlled l T 1 (fun n => ds i (f n)) z
  hessian : ∀ i j, Controlled l T α (fun n => ds i (ds j (f n))) z

structure Normal (l : Filter I) (T α : ℝ) (q : I → Coeff J) (z : Y) : Prop where
  osc : ∀ i j, Controlled l T α (fun n => (q n).excess i j) z
  tend : ∀ i j, Converges l T (fun n => (q n).excess i j) 0 z

theorem heat_split (c : Coeff J) (T : ℝ) (F : Field) (y : Y) :
    c.principal T F y + (∑ i, ∑ j, c.excess i j y * ds i (ds j F) y) = heat T F y := by
  simp only [Coeff.principal,Coeff.excess,heat,sub_mul,Finset.sum_sub_distrib,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

theorem RegularDecay.localize (p : RegularDecay l T α f z)
    (c : Admissible l T f z) (a : Normal l T α q z) (k : Fraction α)
    (v : Decays l T α (fun n => (q n).principal T (f n)) z) : Input l T α f z := by
  refine ⟨c,p.lower.interpolate p.low k.pos k.lt,fun i =>
    (p.first i).interpolate (p.gradient i) k.pos k.lt,?_⟩
  have h (i j) := freeze (a.osc i j) (p.hessian i j) (a.tend i j) (p.second i j)
  exact (v.add (Decays.total fun i => Decays.total (h i))).congr
    (Eventually.of_forall fun _ => heat_split _ _ _ _)

theorem RegularDecay.vanish (p : RegularDecay l T α f z) (t : 0 < T) (s : T ≤ 1)
    (k : Fraction α) (c : Admissible l T f z) (a : Normal l T α q z)
    (v : Decays l T α (fun n => (q n).principal T (f n)) z) :
    Vanishing l T α f z := (p.localize c a k v).interior t s k

end Ricci5.Cylinder
