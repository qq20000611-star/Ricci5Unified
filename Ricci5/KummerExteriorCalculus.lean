import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! Exterior derivatives of one-forms in the real charts of the Kummer
resolution. The pullback identity uses the symmetry of the second derivative
of the coordinate change. -/
noncomputable section
open Function ContinuousAlternatingMap
namespace Ricci5.Kummer.Forms

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev One (E W : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] := E → E →L[ℝ] W

def asOne (α : One E W) (x : E) : E [⋀^Fin 1]→L[ℝ] W := (ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=W) (0 : Fin 1)) (α x)

def dOne (α : One E W) := extDeriv (asOne α)

def pullOne (f : E → V) (α : One V W) : One E W := fun x => (α (f x)).comp (fderiv ℝ f x)

theorem asOne_smoothAt {α : One E W} {x : E} {n : WithTop ℕ∞} (h : ContDiffAt ℝ n α x) :
    ContDiffAt ℝ n (asOne α) x :=
  (ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=W) (0:Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp x h

theorem dOne_closed {α : One E W} {x : E} (h : ContDiffAt ℝ (⊤ : ℕ∞) α x) :
    extDeriv (dOne α) x = 0 :=
  extDeriv_extDeriv_apply (asOne_smoothAt h) (by simp)

theorem dOne_smoothAt {α : One E W} {x : E} (h : ContDiffAt ℝ (⊤ : ℕ∞) α x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (dOne α) x :=
  (alternatizeUncurryFinCLM (n:=1) ℝ E W).contDiff.contDiffAt.comp x
    ((asOne_smoothAt h).fderiv_right (by simp))

theorem pullOne_smoothAt {f : E → V} {α : One V W} {x : E}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hα : ContDiffAt ℝ (⊤ : ℕ∞) α (f x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (pullOne f α) x :=
  (hα.comp x hf).clm_comp (hf.fderiv_right (by simp))

theorem dOne_apply {α : One E W} {x : E} (ha : DifferentiableAt ℝ α x) (u v : E) :
    dOne α x ![u,v]=(fderiv ℝ α x u) v - (fderiv ℝ α x v) u := by
  let A := (ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=W) (0:Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hd : fderiv ℝ (asOne α) x = A.comp (fderiv ℝ α x) := (A.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  simp only [dOne,extDeriv,hd,alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp [A,Fin.removeNth,sub_eq_add_neg,ofSubsingletonLIE_apply,
    Fin.tail] <;> rfl

theorem pullOne_derivative {f : E → V} {α : One V W} {x : E}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (ha : DifferentiableAt ℝ α (f x)) (u v : E) :
    (fderiv ℝ (pullOne f α) x u) v =
      (fderiv ℝ α (f x) (fderiv ℝ f x u)) (fderiv ℝ f x v) +
        α (f x) ((fderiv ℝ (fderiv ℝ f) x u) v) := by
  have hp := ha.hasFDerivAt.comp x (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hJ := (hf.fderiv_right (m:=1) (by exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))).differentiableAt (by decide)
  have h := hp.clm_comp hJ.hasFDerivAt
  rw [show fderiv ℝ (pullOne f α) x = _ from h.fderiv]
  simp [add_comm]

/-- Pulling back the primitive and taking its exterior derivative gives the
pullback of the actual alternating two-form, including for a nonlinear map. -/
theorem dOne_pull {f : E → V} {α : One V W} {x : E}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (ha : ContDiffAt ℝ (⊤ : ℕ∞) α (f x)) (u v : E) :
    dOne (pullOne f α) x ![u,v] = dOne α (f x) ![fderiv ℝ f x u,fderiv ℝ f x v] := by
  rw [dOne_apply ((pullOne_smoothAt hf ha).differentiableAt (by norm_num)),
    dOne_apply (ha.differentiableAt (by norm_num)),pullOne_derivative hf (ha.differentiableAt (by norm_num)),
    pullOne_derivative hf (ha.differentiableAt (by norm_num)),(hf.isSymmSndFDerivAt (by simp)).eq u v]
  abel

end Ricci5.Kummer.Forms
