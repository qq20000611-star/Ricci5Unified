import Ricci5.KummerParametrixMatrix

/-! # A common duration selected only by the frozen principal defects and the row estimates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

variable {I : Type*} {f g l : I → Field} {A : (I → Field) → I → Field}

variable {P₁ P₂ : I → Tower} {R : (I → Tower) → I → Field}

variable {J : Type*} [Fintype J] {a : I → J → Term I T α}

namespace Term
variable (b : Term I T α)

def principal := if degree b.word = 2 then b.m*b.L^α else 0

def timeless := (∀ z, (b.change z).1 = z.1) ∧ 1 ≤ b.L

theorem price_lim (k : Fraction α) : Tendsto b.price (𝓝[>] 0) (𝓝 b.principal) := by
  have h : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have p (e : ℝ) (n : 0 < e) : Tendsto (fun d : ℝ => d^e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow n.ne'] using h.rpow_const (Or.inr n.le)
  change Tendsto (fun d => b.price d) _ _
  by_cases e : degree b.word = 2
  · simpa [price,principal,size,seminorm,e] using
      (((p α k.pos).const_mul (b.m+b.d)).const_add (b.m*b.L^α))
  simpa [price,principal,size,seminorm,e] using
    ((((p (1-α) (sub_pos.mpr k.lt)).const_mul 6).const_mul b.m).mul_const (b.L^α)).add
      (h.const_mul (b.m+b.d))

end Term

theorem duration [Finite I] (k : Fraction α) (l : ∀ i, ∑ j, (a i j).principal < C) :
    ∃ δ ∈ Ioc (0:ℝ) 1, ∀ i, ∑ j, (a i j).price δ ≤ C := by
  have g (i) : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∑ j, (a i j).price δ ≤ C :=
    (tendsto_finsetSum _ (fun j _ => (a i j).price_lim k)).eventually (ge_mem_nhds (l i))
  have u : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  have v : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ 1 := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  obtain ⟨d,x,y,z⟩ := (u.and (v.and (eventually_all.mpr g))).exists
  exact ⟨d,⟨x,y⟩,z⟩

end Ricci5.Parametrix
