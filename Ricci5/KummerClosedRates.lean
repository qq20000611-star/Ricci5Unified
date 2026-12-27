import Ricci5.KummerExteriorCalculus

/-! Evaluation of the closedness identity on three constant real vectors. -/
noncomputable section
open ContinuousAlternatingMap
namespace Ricci5.Kummer.Forms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closed_rates {α : One E ℝ} {p : E} (h : ContDiffAt ℝ (⊤ : ℕ∞) α p)
    (u v w : E) :
    fderiv ℝ (fun y => dOne α y ![v,w]) p u -
    fderiv ℝ (fun y => dOne α y ![u,w]) p v +
    fderiv ℝ (fun y => dOne α y ![u,v]) p w = 0 := by
  have e := extDeriv_apply ((dOne_smoothAt h).differentiableAt (by norm_num)) ![u,v,w]
  have a : (0:Fin 3).removeNth ![u,v,w]=![v,w] := by funext j; fin_cases j <;> rfl
  have b : (1:Fin 3).removeNth ![u,v,w]=![u,w] := by funext j; fin_cases j <;> rfl
  have c : (2:Fin 3).removeNth ![u,v,w]=![u,v] := by funext j; fin_cases j <;> rfl
  rw [dOne_closed h,Fin.sum_univ_three] at e
  simpa [a,b,c,sub_eq_add_neg] using! e.symm

end Ricci5.Kummer.Forms
