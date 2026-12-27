import Ricci5.KummerCylinderTransport
import Ricci5.KummerCylinderEquation

/-! # Freezing an arbitrary positive limiting symbol -/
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

variable (P : BasisChange)

structure OperatorBound (l : Filter I) (T α : ℝ) (q : I → Coeff J) (z : Y) : Prop where
  symbol : ∀ i j, Controlled l T α (fun n => (q n).A i j) z
  drift : ∀ c d i, Controlled l T α (fun n => (q n).B c d i) z
  reaction : ∀ c d, Controlled l T α (fun n => (q n).D c d) z

theorem OperatorBound.transform (b : OperatorBound l T α q (change P.symm z)) :
    OperatorBound l T α (fun n => (q n).transform P) z := by
  refine ⟨fun i j => Controlled.total fun k => Controlled.total fun m =>
    (Controlled.const (P (e k) i)).mul
      (((b.symbol k m).transform P.symm).mul (Controlled.const (P (e m) j))),
    fun c d i => Controlled.total fun k =>
      ((b.drift c d k).transform P.symm).mul (Controlled.const (P (e k) i)),
    fun c d => (b.reaction c d).transform P.symm⟩

theorem OperatorLimit.transform (b : OperatorLimit l T q Q (change P.symm z)) :
    OperatorLimit l T (fun n => (q n).transform P) (Q.transform P) z := by
  refine ⟨fun i j => Upgrade.Converges.total fun k => Upgrade.Converges.total fun m =>
    (Upgrade.Converges.const (P (e k) i)).mul
      (((b.symbol k m).change P.symm).mul (Upgrade.Converges.const (P (e m) j))),
    fun c d i => Upgrade.Converges.total fun k =>
      ((b.drift c d k).change P.symm).mul (Upgrade.Converges.const (P (e k) i)),
    fun c d => (b.reaction c d).change P.symm⟩

theorem OperatorBound.normal (b : OperatorBound l T α q z) (r : OperatorLimit l T q Q z)
    (h : ∀ i j, Q.excess i j z = 0) : NormalSystem l T α q z :=
  ⟨⟨fun i j => (b.symbol i j).sub (Controlled.const (if i=j then 1 else 0)),
    fun i j => ((r.symbol i j).sub (Upgrade.Converges.const (if i=j then 1 else 0))).congr
      (Eventually.of_forall fun _ => rfl) (h i j)⟩,b.drift,b.reaction⟩

theorem transform_normal (b : OperatorBound l T α q z) (r : OperatorLimit l T q Q z)
    (e₀ : pos Q z) :
    ∃ P : BasisChange, NormalSystem l T α (fun n => (q n).transform P) (change P z) := by
  obtain ⟨P,h⟩ := normalize e₀
  refine ⟨P,OperatorBound.normal (Q:=Q.transform P) (OperatorBound.transform P ?_)
    (OperatorLimit.transform P ?_) ?_⟩
  · rwa [change_inv]
  · rwa [change_inv]
  intro i j
  simpa only [Coeff.excess,Coeff.transform,change_inv,sub_eq_zero,Kummer.AxisChart.mat_apply]
    using h i j

end Ricci5.Cylinder
