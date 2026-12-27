import Ricci5.KummerCylinderSymbol

/-! # Strong local convergence in the original coordinates for general positive systems -/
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

variable [Fintype J]

theorem pull_act {v : J → Field} (b : ∀ j, Smooth T (v j) (change P.symm z)) (c : J) :
    Q.act T v c (change P.symm z) =
      (Q.transform P).act T (fun j => v j ∘ change P.symm) c z := by
  have m (j) : Smooth T (v j ∘ change P.symm) (change P (change P.symm z)) := by
    rw [change_inv']
    exact (b j).comp (g:=P.symm) P.symm.contDiff.contDiffAt
  have h := Q.act_transform P m c
  simpa only [Function.comp_assoc,change_cancel,change_inv'] using h

theorem act_decay (c : J) (a : ∀ j, Envelope l T α (u j) (change P.symm z))
    (v : Decays l T α (fun n => (q n).act T (fun j => u j n) c) (change P.symm z)) :
    Decays l T α (fun n => ((q n).transform P).act T
      (fun j => u j n ∘ change P.symm) c) z := by
  apply (v.transform P.symm).congr
  filter_upwards [(joint_map P.symm).eventually (eventually_all.mpr fun j => (a j).smooth)]
    with w m using pull_act P m c

theorem schauder (k : Fraction α) (t : 0 < T) (s : T ≤ 1)
    (a : ∀ j, Envelope p T α (u j) z) (e : ∀ j, fieldLimit p u j =ᶠ[𝓝[slab T] z] 0)
    (b : OperatorBound p T α q z) (r : OperatorLimit p T q Q z) (w : pos Q z)
    (c : J) (i : Admissible p T (u c) z)
    (v : Decays p T α (fun n => (q n).act T (fun j => u j n) c) z) :
    Vanishing p T α (u c) z := by
  obtain ⟨P,g⟩ := transform_normal b r w
  let y := change P z
  let f := fun j n => u j n ∘ change P.symm
  have A (j) : Envelope p T α (u j) (change P.symm y) := by simpa [y] using a j
  have B (j) : Envelope p T α (f j) y := (A j).transform P.symm k
  have E (j) : limit p (f j) =ᶠ[𝓝[slab T] y] 0 :=
    zero_transform P.symm (f:=u j) (by simpa [y,fieldLimit] using e j)
  have h : Vanishing p T α (f c) y := g.vanish (u:=f) t s k
    (fun j => ((B j).bound k).zero k t (E j)) c
    (Admissible.transform P.symm (by simpa [y] using i))
    (act_decay P c A (by simpa [y] using v))
  simpa only [f,Function.comp_assoc,change_cancel] using h.transform P k (B c)

end Ricci5.Cylinder
