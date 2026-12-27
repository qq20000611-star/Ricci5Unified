import Ricci5.KummerBootstrapSpace

/-! # Inductive gain of spatial derivatives for a scalar principal part -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bootstrap

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {P Q : Field → Prop} {n : ℕ} {i j : Ix}

variable {J : Type*} {q : Coeff J}

def rhs (q : Coeff J) (i : Ix) (F G : Field) : Field := ds i G + variation q i F

theorem rhs_rule (a : Rule D P)
    (d : ∀ k j, P (ds i (q.A k j))) (f : ∀ j l, P (ds j (ds l F))) (g : P (ds i G)) :
    P (rhs q i F G) :=
  a.add g (a.total fun k => a.total fun j => a.mul (d k j) (f k j))

namespace Interior
variable (o : Interior T α D) (p : ∀ z ∈ D, pos q z)
include o p

theorem one (a : ∀ k j, low T α D (q.A k j)) (f : high T α D F)
    (g : low T α D G) (eq : EqOn (q.principal T F) G D) (i : Ix) :
    high T α D (ds i F) ∧ EqOn (q.principal T (ds i F)) (rhs q i F G) D := by
  have r (z) (m : z ∈ D) := derive (i:=i) o.frac o.positive (o.slabSet m)
    (o.localize (fun y h => (show System T α q y from ⟨p y h,fun u v => a u v y h⟩)) m)
    (o.localize f m) (o.localize (p:=fun y => q.principal T F y = G y)
      (fun _ l => eq l) m) (o.localize g m) (o.after z m)
  exact ⟨fun y h => (r y h).1,fun y h => (r y h).2⟩

theorem linear (a : ∀ k j, level (low T α D) n (q.A k j)) (f : high T α D F)
    (g : level (low T α D) n G) (eq : EqOn (q.principal T F) G D) :
    level (high T α D) (n+1) F := by
  induction n generalizing F G with
  | zero => exact ⟨f,fun i => (o.one p a f g eq i).1⟩
  | succ n ih =>
    have l k j := (step_iff.mp (a k j)).1
    have r := ih l f (step_iff.mp g).1 eq
    have b := level_lower r
    refine ⟨r,fun i => ?_⟩
    obtain ⟨d,e⟩ := o.one p (fun k j => level_base (a k j)) f (level_base g) eq i
    exact ih l d (rhs_rule (o.levels n) (fun k j => (step_iff.mp (a k j)).2 i)
      (fun j m => (step_iff.mp ((step_iff.mp b).2 m)).2 j)
      ((step_iff.mp g).2 i)) e

end Interior

end Ricci5.Bootstrap
