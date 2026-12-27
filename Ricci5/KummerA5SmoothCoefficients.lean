import Ricci5.KummerA5CoefficientOrder

/-! # Sufficient local hypotheses for smooth single-event coefficients with arbitrary reaction -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {c M : ℝ} {f : Fn}

theorem GlobalF.unweighted (h : GlobalF p f M) (m : 0 ≤ M) (c : ℝ) :
    LocalF p c f 0 M := by
  intro u v
  have s : window p c u ⊆ p.strip := fun _ x => x.1
  refine ⟨by rw [Real.rpow_zero,mul_one]; exact h.sup.restrict s,?_⟩
  refine (h.osc.restrict s).mono (le_mul_of_one_le_right m ?_)
  have t := Real.rpow_le_rpow_of_exponent_ge v.pos (v.small.le.trans p.radius.2)
    (show (0:ℝ)-p.α ≤ 0 by linarith [p.holder.pos])
  rwa [Real.rpow_zero] at t

theorem Coefficients.smooth_single {ι : Type} (P : Coefficients ι) (p : Params)
    (a : ContDiffOn ℝ ∞ P.A p.strip) (e : evenOn p P.A) (t : P.A (p.T,0) = p.a)
    (d : ContDiffOn ℝ ∞ P.B p.strip) (o : oddOn p P.B)
    (m : 0 ≤ M) (g : ∀ i j, GlobalF p (P.C i j) M) :
    ∃ L, 0 ≤ L ∧ P.Local p .one L := by
  have h : ContDiffOn ℝ ∞ (P.defect p) p.strip := a.sub contDiffOn_const
  have v : evenOn p (P.defect p) := fun x s => congrArg (· - p.a) (e x s)
  obtain ⟨A,k,y⟩ := even_order h v (sub_eq_zero.mpr t)
  obtain ⟨B,l,z⟩ := odd_order d o
  refine ⟨A+B+M,by positivity,?_⟩
  intro c w u r
  rw [w.one_zero] at r ⊢
  exact ⟨(y r).mono r.pos (by linarith),(z r).mono r.pos (by linarith),
    fun i j => ((g i j).unweighted m 0 r).mono r.pos (by linarith)⟩

end Ricci5.Kummer.Terminal
