import Ricci5.FibreGaugedFamily
import Ricci5.KummerB3Osc
import Mathlib.Analysis.Calculus.MeanValue

/-! # Partial derivatives in a fixed real marking -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

abbrev X := Fin 4 → ℝ
abbrev IX := Fin 4
abbrev Mx := Matrix IX IX ℝ
abbrev Param (m : ℕ) := Fin m → ℝ

variable {d : ℕ} {x : Param d} {f g : Param d → ℝ}

def diff : List (Fin d) → (Param d → ℝ) → Param d → ℝ
  | [], f => f
  | i::l, f => D (diff l f) i

@[simp] theorem diff_nil : diff [] f = f := rfl
@[simp] theorem diff_cons (l : List (Fin d)) (i : Fin d) :
    diff (i::l) f = D (diff l f) i := rfl

theorem diff_append (l t : List (Fin d)) : diff (l++t) f = diff l (diff t f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,diff_cons,ih,diff_cons]

theorem partial_smooth (h : ContDiffAt ℝ ∞ f x) (i : Fin d) :
    ContDiffAt ℝ ∞ (D f i) x :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem diff_smooth (h : ContDiffAt ℝ ∞ f x) (l : List (Fin d)) :
    ContDiffAt ℝ ∞ (diff l f) x := by
  induction l with
  | nil => exact h
  | cons i l ih => exact partial_smooth ih i

theorem diff_germ (e : f =ᶠ[𝓝 x] g) (l : List (Fin d)) : diff l f =ᶠ[𝓝 x] diff l g := by
  induction l with
  | nil => exact e
  | cons i l ih => exact (eventually_eventually_nhds.mpr ih).mono fun _ h => partial_germ_eq h i

theorem diff_commute {O : Set (Param d)} (op : IsOpen O)
    (sm : ∀ y ∈ O, ContDiffAt ℝ ∞ f y) (h : x ∈ O) (l : List (Fin d)) (i : Fin d) :
    diff l (D f i) x = D (diff l f) i x := by
  induction l generalizing x with
  | nil => rfl
  | cons k l ih =>
    rw [diff_cons,diff_cons]
    refine Eq.trans (partial_germ_eq (h := D (diff l f) i) ?_ k)
      (partials_commute ((diff_smooth (sm x h) l).of_le (by simp)) k i)
    exact Filter.eventually_of_mem (op.mem_nhds h) fun _ hm => ih hm

theorem partial_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (j : Fin d) : D (fun y => f y + g y) j x = D f j x + D g j x := by
  rw [partialDeriv,fderiv_fun_add hf hg]; rfl

theorem partial_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (j : Fin d) : D (fun y => f y - g y) j x = D f j x - D g j x := by
  rw [partialDeriv,fderiv_fun_sub hf hg]; rfl

theorem partial_sum {ι : Type*} [Fintype ι] {F : ι → Param d → ℝ}
    (h : ∀ i, DifferentiableAt ℝ (F i) x) (j : Fin d) :
    D (fun y => ∑ i, F i y) j x = ∑ i, D (F i) j x := by
  simp only [partialDeriv,fderiv_fun_sum (fun i _ => h i),_root_.sum_apply]

theorem partial_scale (hf : DifferentiableAt ℝ f x) (c : ℝ) (i : Fin d) :
    D (fun y => c*f y) i x = c * D f i x := by
  rw [partialDeriv,fderiv_const_mul hf]
  rfl

theorem diff_scale {O : Set (Param d)} (op : IsOpen O)
    (sm : ∀ y ∈ O, ContDiffAt ℝ ∞ f y) (c : ℝ) (l : List (Fin d)) (hx : x ∈ O) :
    diff l (fun y => c*f y) x = c*diff l f x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [diff_cons,diff_cons,← partial_scale ((diff_smooth (sm x hx) l).differentiableAt
      (by simp)) c i]
    exact partial_germ_eq (Filter.eventually_of_mem (op.mem_nhds hx) fun _ h => ih h) i

theorem expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Param d →L[ℝ] E) (v : Param d) : A v = ∑ i, v i • A (Pi.single i 1) := by
  have e : v = ∑ i, v i • Pi.single i (1:ℝ) := by
    ext j; simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [e,map_sum]
  simp only [map_smul]

theorem op_bound {C : ℝ} (c : 0 ≤ C) (h : ∀ i, |D f i x| ≤ C) :
    ‖fderiv ℝ f x‖ ≤ d*C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [expansion]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, ‖v‖*C := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (by rw [Real.norm_eq_abs]; exact h i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

end Ricci5.Kummer.AxialGauge
