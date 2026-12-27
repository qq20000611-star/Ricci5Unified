import Ricci5.KummerB2Full
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The real-power calculus for uniformly positive quantities -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g : Quantity Ω m ι}

def Lower (U : Region Ω m) (f : Quantity Ω m ι) :=
  ∃ c > 0, ∀ w p, p ∈ U.dom w → ∀ j, c ≤ f w p j

theorem Lower.pos (a : Lower U f) (w p) (hp : p ∈ U.dom w) (j) : 0 < f w p j :=
  let ⟨_,h,k⟩ := a
  h.trans_le (k w p hp j)

theorem Lower.of_inv (h : ∀ w p, p ∈ U.dom w → ∀ j, 0 < f w p j)
    (b : BoundQ U (fun w p j => (f w p j)⁻¹)) : Lower U f := by
  obtain ⟨C,c,k⟩ := b
  refine ⟨(C+1)⁻¹,by positivity,fun w p hp j => ?_⟩
  rw [inv_le_comm₀ (by positivity) (h w p hp j)]
  exact (le_abs_self _).trans ((k w p hp j).trans (by linarith))

theorem Lower.mul (a : Lower U f) (b : Lower U g) :
    Lower U (fun w p i => f w p i*g w p i) := by
  obtain ⟨C,c,k⟩ := a
  obtain ⟨E,e,h⟩ := b
  exact ⟨C*E,by positivity,fun w p hp i => mul_le_mul (k w p hp i) (h w p hp i)
    e.le (c.le.trans (k w p hp i))⟩

theorem partial_rpow {p : Param m} {u : Param m → ℝ} (h : DifferentiableAt ℝ u p)
    (k : 0 < u p) (t : ℝ) (i) :
    D (fun q => u q ^ t) i p = t*u p ^ (t-1)*D u i p := by
  rw [partialDeriv,(h.hasFDerivAt.rpow_const (p:=t) (Or.inl k.ne')).fderiv]
  rfl

theorem Full.rpow (a : Full U f) (b : Lower U f) (t : ℝ) :
    Full U (fun w p j => f w p j ^ t) := by
  have d (s : ℝ) : SmoothQ U (fun w p i => f w p i ^ s) :=
    fun w p hp i => (a.smooth _ _ hp i).rpow_const_of_ne (b.pos _ _ hp i).ne'
  have k (s : ℝ) : BoundQ U (fun w p i => f w p i ^ s) := by
    obtain ⟨C,_,h⟩ := a.val
    obtain ⟨L,l,e⟩ := b
    obtain ⟨K,H⟩ := isCompact_Icc.bddAbove_image
      (show ContinuousOn (fun x : ℝ => x ^ s) (Icc L C) from
        continuousOn_id.rpow_const fun _ hx => Or.inl (l.trans_le hx.1).ne')
    refine ⟨max 0 K,le_max_left ..,fun w p hp i => ?_⟩
    have m : f w p i ∈ Icc L C := ⟨e w p hp i,(le_abs_self _).trans (h w p hp i)⟩
    rw [abs_of_pos (Real.rpow_pos_of_pos (l.trans_le m.1) _)]
    exact (H (mem_image_of_mem _ m)).trans (le_max_right ..)
  intro n
  induction n generalizing t with
  | zero => exact POrder.zero (d t) (k t)
  | succ n ih =>
    apply POrder.step (d t) (k t)
    intro i
    refine (((Full.scalar U t n).mul (ih (t-1))).mul (a.derivative i n)).congr ?_
    intro w p hp j
    exact (partial_rpow ((a.smooth _ _ hp j).differentiableAt (by simp))
      (b.pos _ _ hp j) t i).symm

theorem Lower.rpow (b : Lower U f) (a : Full U f) (t : ℝ) :
    Lower U (fun w p j => f w p j ^ t) := by
  apply Lower.of_inv (fun w p hp j => Real.rpow_pos_of_pos (b.pos _ _ hp j) _)
  exact ((a.rpow b (-t)).congr (g:=fun w p j => (f w p j ^ t)⁻¹)
    fun w p hp j => Real.rpow_neg (b.pos _ _ hp j).le t).val

end Ricci5.Kummer.AxialGauge
