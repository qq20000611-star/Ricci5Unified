import Ricci5.KummerChannelLaw

/-! # Testing covariance on the coordinate functions and principal symbol -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Channel

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

open Matrix
variable {a b c : Law} {θ : Ix → Field}

def carries (T : ℝ) (a b : Law) (φ : Ix → Field) (z : Y) :=
  base b (moveTo φ z) = diff φ z * base a z * (diff φ z)ᵀ ∧
    ∀ i, a.act T (φ i) z = -b.b i (moveTo φ z)

theorem pull_symbol (r : Sheet T α φ ψ D R) (p : z ∈ D) :
    mat (symbol (pullOp q φ ψ) (moveTo φ z)) = diff φ z * mat (symbol q z) * (diff φ z)ᵀ := by
  rw [diff,←mat_raise]
  ext i j
  exact r.pull_values q p i j

theorem proportional (r : Sheet T α φ ψ D R) (p : z ∈ D) (l : prior T α F z) :
    (pullOp (chartOp a.m) φ ψ).principal T (F ∘ moveTo ψ) (moveTo φ z) =
      a.act T F z - ∑ j, ds j (F ∘ moveTo ψ) (moveTo φ z) * a.act T (φ j) z := by
  obtain ⟨S,u,e,v,w⟩ := through r p l
  have t := restrict r v e
  rw [t.principal_chain _ w u]
  simp only [Law.act,t.advect_chain w u a.b,mul_sub,Finset.sum_sub_distrib]
  ring

theorem pushed (r : Sheet T α φ ψ D R) (p : z ∈ D) (h : carries T a b φ z)
    (l : prior T α F z) :
    b.act T (F ∘ moveTo ψ) (moveTo φ z) = a.act T F z := by
  have d := h.1.trans (pull_symbol (q:=chartOp a.m) r p).symm
  have e i j : b.m i j (moveTo φ z) = (pullOp (chartOp a.m) φ ψ).A i j (moveTo φ z) :=
    congrArg (fun U : Mat => U i j) d
  have u : (chartOp b.m).principal T (F ∘ moveTo ψ) (moveTo φ z) =
      (pullOp (chartOp a.m) φ ψ).principal T (F ∘ moveTo ψ) (moveTo φ z) := by
    simp only [Coeff.principal,chartOp,e]
  rw [Law.act,u,proportional r p l]
  simp only [h.2,mul_neg,Finset.sum_neg_distrib,advect,sub_neg_eq_add,
    fun j => mul_comm (ds j (F ∘ moveTo ψ) (moveTo φ z)) (b.b j (moveTo φ z))]
  ring

end Ricci5.Channel
