import Ricci5.KummerCylinderJet

/-! # Limit equations for parabolic systems in a fixed window -/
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

variable {p : Ultrafilter I} {Q : Coeff J} {L : J → Field}

structure OperatorLimit (l : Filter I) (T : ℝ) (q : I → Coeff J) (Q : Coeff J) (z : Y) : Prop where
  symbol : ∀ i j, Converges l T (fun n => (q n).A i j) (Q.A i j) z
  drift : ∀ c d i, Converges l T (fun n => (q n).B c d i) (Q.B c d i) z
  reaction : ∀ c d, Converges l T (fun n => (q n).D c d) (Q.D c d) z

namespace OperatorLimit

variable (b : OperatorLimit l T q Q z)
include b

theorem principal (a : JetLimit l T f F z) :
    Converges l T (fun n => (q n).principal T (f n)) (Q.principal T F) z :=
  a.clock.sub (Upgrade.Converges.total fun i => Upgrade.Converges.total fun j =>
    (b.symbol i j).mul (a.second i j))

theorem contract (a : JetLimit l T f F z) (c d : J) :
    Converges l T (fun n => (q n).contract c d (f n)) (Q.contract c d F) z :=
  ((b.reaction c d).mul a.value).add (Upgrade.Converges.total fun i =>
    (b.drift c d i).mul (a.spatial i))

variable [Fintype J]

theorem act (a : ∀ j, JetLimit l T (u j) (L j) z) (c : J) :
    Converges l T (fun n => (q n).act T (fun j => u j n) c) (Q.act T L c) z :=
  (b.principal (a c)).sub (Upgrade.Converges.total fun d => b.contract (a d) c d)

theorem equation [l.NeBot] (h : z ∈ slab T) (a : ∀ j, JetLimit l T (u j) (L j) z)
    (c : J) (v : Converges l T (fun n => (q n).act T (fun j => u j n) c) G z) :
    Q.act T L c z = G z :=
  tendsto_nhds_unique ((b.act a c).point h) (v.point h)

end OperatorLimit

def fieldLimit (p : Ultrafilter I) (u : J → I → Field) (j : J) := limit p (u j)

theorem classical_limit [Fintype J] (h : z ∈ slab T) (k : Fraction α) (v : 0 < T)
    (b : OperatorLimit p T q Q z) (a : ∀ j, JetBound p T α (u j) z)
    (c : J) (g : Converges p T (fun n => (q n).act T (fun j => u j n) c) G z) :
    Second T α (fieldLimit p u c) z ∧ Q.act T (fieldLimit p u) c z = G z :=
  ⟨(a c).regular k v,b.equation h (fun j => (a j).converges k v h) c g⟩

end Ricci5.Cylinder
