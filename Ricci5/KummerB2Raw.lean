import Ricci5.KummerB2Mean

/-! # From the usual uniform smooth metric hypotheses to Taylor control -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}

theorem Joint.param (a : Joint U R f) (l) : Joint U R (AxialGauge.param f l) := by
  induction l with
  | nil => exact a
  | cons i l ih => exact ih.derivative i

theorem Joint.swap_param (a : Joint U R f) (l) (i) :
    OnRegion U R (AxialGauge.param (dx f i) l) (dx (AxialGauge.param f l) i) := by
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons k l ih =>
    exact fun t x hx => (ih.da k t x hx).trans ((a.param l).symm k i t x hx)

theorem Second.rewrite (h : ∀ i, OnRegion U R (F i) (G i)) :
    Agree R (rem U f F) (rem U f G) := by
  rintro ⟨a,j⟩ x hx
  have e : ∀ i, F i a.w a.p j x = G i a.w a.p j x := fun i => (h i).atPoint a.hp _ hx
  simp only [rem,tangent,before,e]

namespace Raw
variable (a : Raw U R f)
include a

theorem part (i) : Raw U R (dx f i) :=
  ⟨a.1.part i,fun l => Uniform.congr (Uniform.derivative (a.2 l) i) (a.1.swap_param l i).symm⟩

theorem first : Val R (slope U f) := val_slope a.1 fun i => (a.derivative i).values
theorem error : Val R (rem U f (da f)) := val_rem a.1 fun i => (a.derivative i).first

theorem basic : Basic U R f := by
  refine ⟨a.values,?_⟩
  intro n
  induction n generalizing f with
  | zero =>
    have sm : Smooth R (slope U f) := fun t x hx =>
      contDiffAt_const.mul ((a.values.after.smooth t _ hx).sub (a.values.before.smooth t _ hx))
    have g : ∀ i, Val R (AxialGauge.part (slope U f) i) := by
      intro i r hr
      obtain ⟨C,c,b⟩ := (a.part i).first r hr
      refine ⟨C,c,fun t x hx => ?_⟩
      rw [slope_part a.values i t _ (closedBall_subset_ball hr.2 hx)]
      exact b t x hx
    exact Order.zero sm (a.first.holder sm g (by norm_num [half]) (by norm_num [half]))
  | succ n ih =>
    exact Order.step (ih a).smooth a.first fun i =>
      (ih (a.part i)).congr fun t x hx => (slope_part a.values i t x hx).symm

theorem second : Second U R f (da f) := by
  intro n
  induction n generalizing f with
  | zero =>
    have sm : Smooth R (rem U f (da f)) := by
      intro t x hx
      refine contDiffAt_const.mul (((a.values.after.smooth t x hx).sub
        (a.values.before.smooth t x hx)).sub ?_)
      exact ContDiffAt.sum (fun i _ =>
        contDiffAt_const.mul ((a.derivative i).values.before.smooth t x hx))
    have g : ∀ i, Val R (AxialGauge.part (rem U f (da f)) i) := by
      intro i r hr
      obtain ⟨C,c,b⟩ := (a.part i).error r hr
      refine ⟨C,c,fun t x hx => ?_⟩
      have h := closedBall_subset_ball hr.2 hx
      rw [rem_part a.values (fun l => (a.derivative l).values) i t x h,
        ← Second.rewrite (f:=dx f i) (fun l => a.1.symm l i) t x h]
      exact b t x hx
    exact Order.zero sm (a.error.holder sm g (by norm_num [half]) (by norm_num [half]))
  | succ n ih =>
    have sm : Smooth R (rem U f (da f)) := (ih a).smooth
    apply Order.step sm a.error
    intro i
    apply (ih (a.part i)).congr
    intro t x hx
    rw [rem_part a.values (fun l => (a.derivative l).values) i t x hx]
    exact Second.rewrite (fun l => a.1.symm l i) t x hx

theorem mixed : Mixed U R f := by
  intro n
  induction n generalizing f with
  | zero => exact a.basic
  | succ n ih => exact ⟨a.basic,a.second,fun i => ih (a.derivative i)⟩

end Raw
end Ricci5.Kummer.AxialGauge
