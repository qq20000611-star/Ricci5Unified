import Ricci5.KummerHeatJetContraction

/-! # Applying contractions to parabolic fields -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatJet

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Compensate
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {I : Type*} [Fintype I] {ξ : I → Field} {b : Ix → Field} {Z : I → Ix → Field}

variable {m : Ix → Ix → Field}

def evaluate (m : Ix → Ix → Field) (u v : Ix → Field) : Field :=
  fun y => ∑ i, ∑ j, m i j y * u i y * v j y

def matrix (T : ℝ) (q : Coeff J) (z : Y) (m : Ix → Ix → Field) (i j : Ix) :=
  code T q z (m i j)

variable {u v : Ix → Field}

theorem second_eval (p : 0 < T) (h : ∀ i j, Second T α (m i j) z)
    (c : ∀ i, Second T α (u i) z) (d : ∀ j, Second T α (v j) z) :
    Second T α (evaluate m u v) z :=
  Second.total p fun i => Second.total p fun j => ((h i j).mul (c i) p).mul (d j) p

theorem code_eval (q : Coeff J) (p : 0 < T) (l : z ∈ slab T)
    (h : ∀ i j, Smooth T (m i j) z) (c : ∀ i, Smooth T (u i) z)
    (d : ∀ j, Smooth T (v j) z) :
    code T q z (evaluate m u v) =
      form (matrix T q z m) (fun i => code T q z (u i)) (fun j => code T q z (v j)) := by
  have r i j := ((h i j).mul (c i)).mul (d j)
  have w i := Smooth.total (fun j => r i j)
  unfold evaluate form
  refine (code_total q p l w).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [code_total q p l (r i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [code_mul q p l ((h i j).mul (c i)) (d j),code_mul q p l (h i j) (c i)]
  rfl

theorem match_eval {a : Square} {g : Ix → Ix → Jet a} {x y : Ix → Jet a}
    (r : ∀ i j, Match z (m i j) (g i j))
    (c : ∀ i, Match z (u i) (x i)) (d : ∀ j, Match z (v j) (y j)) :
    Match z (evaluate m u v) (form g x y) :=
  Match.total fun i => Match.total fun j => ((r i j).mul (c i)).mul (d j)

end Ricci5.HeatJet
