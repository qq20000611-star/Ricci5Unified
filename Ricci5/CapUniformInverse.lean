import Ricci5.CapFullInverse

/-! Assembling the two independent parts of the conditional projected
inverse. Truncation-dependent ordinary inverses and jet constants give
existence. Only the scaled estimates enter the final constant. -/
noncomputable section
open Set
namespace Ricci5.PeriodMoments.AxialHolder
open Ricci5.Kummer.CapHeat Ricci5.CapMoments

variable {X Y V : ℕ → Type*}
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
    [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)]
    {T L : ℕ → ℝ} {α : ℝ}

abbrev Systems (T L : ℕ → ℝ) (α : ℝ) (X Y : ℕ → Type*)
    [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
    [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] :=
  ∀ n, ProjectedSystem (T n) (L n) α (X n) (Y n)

structure Solution (a : Systems T L α X Y) (n : ℕ) where
  f : Y n
  w : X n
  v : Space (T n) (L n) α
  equation : (a n).Solves f w v

/-- The section and source norms can be chosen as the actual scaled norms.
The multiplier has an ordinary Hölder norm at fixed n and an additional
weighted measurement on the family. -/
structure Observations (T L : ℕ → ℝ) (α : ℝ) (X : ℕ → Type*) where
  point : ℕ → Type
  inhabited : ∀ n, Nonempty (point n)
  weight : ∀ n, Space (T n) (L n) α → ℝ
  value : ∀ n, X n → point n → ℝ
  nn : ∀ n v, 0≤weight n v
  pos : ∀ n w p, 0≤value n w p

variable (a : Systems T L α X Y) (obs : Observations T L α X)
def norms : StripNorms (Solution a) (fun n _ => obs.point n) where
  X _ d := ‖d.w‖
  Y _ d := ‖d.f‖
  Λ n d := obs.weight n d.v
  value n d := obs.value n d.w
  value_nn n d := obs.pos n d.w
  nonempty n _ := obs.inhabited n
  section_nn _ _ := norm_nonneg _
  data_nn _ _ := norm_nonneg _
  multiplier_nn n d := obs.nn n d.v

theorem uniform_inverse {e : DyadicError} {S C K H : ℝ}
    (jets : ∀ n, (a n).JetEstimates (V n))
    (hs : 0<S) (hc : 0≤C) (hk : 0≤K) (hh : 0≤H)
    (sch : (norms a obs).LocalSchauder S)
    (boxes : (norms a obs).ProjectedBoxes e α C K H)
    (compactness : (norms a obs).ModelCompactness) :
    ∃ B : ℝ, 0<B ∧ ∃ N : ℕ, ∀ n≥N,
      ∃ (W : Y n →L[ℝ] X n) (R : Y n →L[ℝ] Space (T n) (L n) α),
        ∀ f, (a n).Solves f (W f) (R f) ∧
          (∀ w v, (a n).Solves f w v → w=W f ∧ v=R f) ∧
          ‖W f‖+obs.weight n (R f)≤B*‖f‖ ∧
          obs.weight n (R f)≤projectionConstant e C K H*(‖f‖+e.error n*‖W f‖) := by
  obtain ⟨B,hB,N,hN⟩ := (norms a obs).uniform_cap_estimate hs hc hk hh sch boxes compactness
  refine ⟨B,hB,N,fun n hn => ?_⟩
  obtain ⟨W,R,solve⟩ := (a n).full_inverse (jets n)
  refine ⟨W,R,fun f => ?_⟩
  let d : Solution a n := ⟨f,W f,R f,(solve f).1⟩
  exact ⟨(solve f).1,(solve f).2,hN n hn d,(norms a obs).scaled_multiplier hc hk hh boxes n d⟩

end Ricci5.PeriodMoments.AxialHolder
