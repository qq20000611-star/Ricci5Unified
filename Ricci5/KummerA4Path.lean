import Ricci5.KummerA4Drift

/-! # The terminal ODE on the given time strip and its reflected path -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

open scoped NNReal

structure Path (p : Params) (B : Fn) (z : ℝ) (b : ℝ → ℝ) : Prop where
  terminal : b p.T = z
  deriv : ∀ t ∈ p.I, HasDerivWithinAt b (-B (t,b t)) p.I t

theorem Drift.path (d : Drift p B G M) (z : ℝ) : ∃ b, Path p B z b := by
  let N : ℝ≥0 := ⟨M,d.nn⟩
  let R : ℝ≥0 := ⟨M*(p.T-p.t₀),mul_nonneg d.nn (sub_nonneg.mpr p.span.le)⟩
  have a : IsPicardLindelof (fun t x => -B (t,x))
      (⟨p.T,p.last⟩ : Icc p.t₀ p.T) z R 0 N N := by
    refine ⟨fun t i => (d.lipschitz i).lipschitzOnWith,
      fun x _ => d.slice x,fun t i x _ => ?_,?_⟩
    · rw [norm_neg,Real.norm_eq_abs]; exact d.bound (t,x) i
    change M*max (p.T-p.T) (p.T-p.t₀) ≤ M*(p.T-p.t₀)-(↑(0:ℝ≥0):ℝ)
    rw [sub_self,max_eq_right (sub_nonneg.mpr p.span.le),NNReal.coe_zero,sub_zero]
  obtain ⟨f,x,i⟩ := a.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨f,x,i⟩

theorem Path.reflect (a : Path p B z b) (w : oddOn p B) :
    Path p B (-z) (fun t => -b t) := by
  refine ⟨congrArg Neg.neg a.terminal,fun t i => ?_⟩
  have e : B (t,-b t) = -B (t,b t) := w (t,b t) i
  rw [e]; exact (a.deriv _ i).neg

theorem Path.cont (a : Path p B z b) : ContinuousOn b p.I :=
  fun _ i => (a.deriv _ i).continuousWithinAt

theorem Path.left (a : Path p B z b) (i : t ∈ Ioc p.t₀ p.T) :
    HasDerivWithinAt b (-B (t,b t)) (Iic t) t :=
  (a.deriv _ (Ioc_subset_Icc_self i)).mono_of_mem_nhdsWithin
    (mem_of_superset (Icc_mem_nhdsLE i.1) (Icc_subset_Icc_right i.2))

theorem Path.unique (a : Path p B z b) (d : Drift p B G M) (k : Path p B z χ) :
    EqOn b χ p.I :=
  ODE_solution_unique_of_mem_Icc_left (v:=fun t x => -B (t,x)) (s:=fun _ => univ)
    (fun _ h => (d.lipschitz (Ioc_subset_Icc_self h)).lipschitzOnWith)
    a.cont (fun _ i => a.left i) (fun _ _ => trivial)
    k.cont (fun _ i => k.left i) (fun _ _ => trivial) (a.terminal.trans k.terminal.symm)

theorem Path.lip (a : Path p B z b) (d : Drift p B G M) (i : s ∈ p.I) (j : t ∈ p.I) :
    |b t-b s| ≤ M*|t-s| := by
  simp only [←Real.norm_eq_abs]
  exact (convex_Icc p.t₀ p.T).norm_image_sub_le_of_norm_hasDerivWithin_le a.deriv
    (fun x v => by simpa only [norm_neg,Real.norm_eq_abs] using d.bound (x,b x) v) i j

theorem Path.displacement (a : Path p B z b) (d : Drift p B G M) (j : t ∈ p.I) :
    |b t-z| ≤ M*(p.T-t) := by
  simpa only [a.terminal,abs_sub_comm t p.T,abs_of_nonneg (sub_nonneg.mpr j.2)]
    using a.lip d p.last j

end Anchor

end Ricci5.Kummer.Terminal
