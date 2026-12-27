import Ricci5.KummerB2Uniform

/-! # A finite expansion of the covector connection Laplacian -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

/-- For each contracted (i,k) there is a second-order term, four
one-connection terms for each l and two double-connection terms per l,t. -/
abbrev Slot := IX × IX × Option (IX × (IX ⊕ (Bool × IX)))
abbrev Coeff := IX → Slot → ℝ

namespace Slot
def entry (j : IX) : Slot → IX
  | (_,_,none) => j
  | (_,_,some (l,.inl a)) => if a=2 then j else l
  | (_,_,some (_,.inr (_,t))) => t

def indices : Slot → List IX
  | (i,k,none) => [i,k]
  | (i,k,some (l,.inl a)) => if a=0 then [] else if a=1 then [i] else if a=2 then [l] else [k]
  | (_,_,some (_,.inr _)) => []

theorem size (s : Slot) : (indices s).length ≤ 2 := by
  rcases s with ⟨i,k,_|⟨l,a|⟨b,t⟩⟩⟩
  · simp [indices]
  · simp only [indices]; split_ifs <;> simp
  · simp [indices]
end Slot

def rowCoef (g : X → Mx) (x : X) (j : IX) : Slot → ℝ
  | (i,k,none) => (g x)⁻¹ i k
  | (i,k,some (l,.inl a)) => -((g x)⁻¹ i k *
      if a=0 then D (fun z => christoffel g z l k j) i x
      else if a=1 then christoffel g x l k j
      else if a=2 then christoffel g x l i k
      else christoffel g x l i j)
  | (i,k,some (l,.inr (a,t))) => (g x)⁻¹ i k *
      if a then christoffel g x l i k * christoffel g x t l j
      else christoffel g x l i j * christoffel g x t k l

def pick (v : X → X) (j : IX) (s : Slot) :=
  diff (Slot.indices s) (fun x => v x (Slot.entry j s))
def row (A : X → Coeff) (v : X → X) (x : X) (j : IX) :=
  ∑ s, A x j s * pick v j s x

set_option maxHeartbeats 800000 in
theorem row_formula {g : X → Mx} {v : X → X} {x}
    (h : RegularAt g x) (a : ∀ j, ContDiffAt ℝ 2 (fun z => v z j) x) (j) :
    row (rowCoef g) v x j = roughOne g v x j := by
  rw [row,roughOne]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [nablaTensor,grad_deriv h a]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_bool,show ∀ f : IX → ℝ, ∑ a, f a = f 0+f 1+f 2+f 3 from Fin.sum_univ_four]
  norm_num [rowCoef,pick,Slot.entry,Slot.indices,gradOne,connOne,Fin.ext_iff,Fin.sum_univ_four]
  ring

theorem ChartMetric.coefficients {G : Ω → X → Mx} (h : ChartMetric R G) (j) (s : Slot) :
    Uniform R (fun w x => rowCoef (G w) x j s) := by
  rcases s with ⟨i,k,_|⟨l,a|⟨b,t⟩⟩⟩
  · exact h.inverse i k
  · simp only [rowCoef]
    split_ifs
    · exact ((h.inverse i k).mul ((h.gamma l k j).derivative i)).neg
    · exact ((h.inverse i k).mul (h.gamma l k j)).neg
    · exact ((h.inverse i k).mul (h.gamma l i k)).neg
    · exact ((h.inverse i k).mul (h.gamma l i j)).neg
  · cases b
    · exact (h.inverse i k).mul ((h.gamma l i j).mul (h.gamma t k l))
    · exact (h.inverse i k).mul ((h.gamma l i k).mul (h.gamma t l j))

end Ricci5.Kummer.AxialGauge
