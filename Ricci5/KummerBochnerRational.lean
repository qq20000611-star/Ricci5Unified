import Ricci5.KummerBochnerMoving
import Ricci5.KummerBootstrapMatrix

/-! # Rationality of the inverse-metric equation in heat coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Bochner

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {a : Square} {U₁ U₂ : Ix → Jet a} {g : Ix → Ix → Jet a} {w : Row}

open Bootstrap
variable {m : Ix → Ix → Field} {P : Field → Prop}

def fieldD (m : Ix → Ix → Field) (z : Y) (i j k : Ix) := ∑ l, m i l z * ds l (m j k) z

def remainder (m : Ix → Ix → Field) (i j : Ix) : Field :=
  fun z => forcing (evaluateAt m z) (fieldD m z) i j

def chartOp (m : Ix → Ix → Field) : Coeff (Ix × Ix) :=
  ⟨m,fun _ _ _ => 0,fun _ _ => 0⟩

theorem inner_rule {A U V : Y → Square} (r : Rule D P)
    (p : ∀ i j, P (fun z => A z i j)) (u : ∀ i j, P (fun z => U z i j))
    (v : ∀ i j, P (fun z => V z i j)) :
    P (fun z => inner (A z) (U z) (V z)) :=
  r.total fun i => r.total fun j => r.mul (u i j)
    (r.total fun k => r.total fun l => r.mul (r.mul (v k l) (p i k)) (p j l))

theorem rational (r : Rule D P) (u : ∀ i j, P (m i j))
    (v : ∀ i j k, P (ds i (m j k))) (p : ∀ y ∈ D, invertible (evaluateAt m y))
    (i j : Ix) : P (remainder m i j) := by
  have w l n d : P (fun y => fieldD m y l n d) :=
    r.total fun k => r.mul (u l k) (v k n d)
  have c l n d : P (fun y => koszul (fieldD m y) l n d) := by
    simp only [koszul,div_eq_mul_inv]
    exact r.mul (r.sub (r.add (w d l n) (w n l d)) (w l n d)) (r.const _)
  have e k l : P (fun y => dual (evaluateAt m y) k l) :=
    r.inverse (m:=fun y => mat (evaluateAt m y)) u p k l
  exact r.neg (r.mul (r.const 2) (inner_rule (A:=fun y => dual (evaluateAt m y))
    (U:=fun y => koszul (fieldD m y) i) (V:=fun y => koszul (fieldD m y) j) r e (c i) (c j)))

theorem regularity (o : Interior T α D)
    (p : ∀ y ∈ D, pos (chartOp m) y) (d : ∀ i j, high T α D (m i j))
    (e : ∀ i j, EqOn ((chartOp m).principal T (m i j)) (remainder m i j) D) (i j : Ix) :
    ContDiffOn ℝ ∞ (m i j) D := by
  have h : Quasi T α D (chartOp m) (fun x => m x.1 x.2) (fun x => remainder m x.1 x.2) := by
    refine ⟨p,fun x => d _ _,fun x => e _ _,fun {P} r w l => ?_⟩
    have u i j := w (i,j)
    exact ⟨u,fun x => rational r u (fun k i j => l (i,j) k)
      (fun y h => pos_inv (pos_symbol (p y h))) x.1 x.2⟩
  exact h.smooth o (i,j)

end Ricci5.Bochner
