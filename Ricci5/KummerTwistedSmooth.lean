import Ricci5.KummerTwistedRotation

/-! # Smooth dependence on the center, phase and dilation, including infinite twisting radius -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Twisted

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open Mark Collar
variable [FlatShape] {x y : E} {t r a b S T α η : ℝ} {q w : C2} {v u : Spin} {z : Y}

variable {p : Rotation} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → Rotation} {c : V → ℝ} {A B : V → C2} {l : V}

theorem regular (h : Band (f l).1) (d : ContDiffAt ℝ ∞ f l) (k : ContDiffAt ℝ ∞ A l) :
    ContDiffAt ℝ ∞ (fun y => unwind (f y) (A y)) l ∧
    ContDiffAt ℝ ∞ (fun y => wind (f y) (A y)) l := by
  by_cases e : 0 < (f l).2
  · have v : ContDiffAt ℝ ∞ (fun y => param (f y)) l :=
      (d.snd.inv e.ne').smul ((guide_smooth h).comp (f:=fun y => (f y).1) l d.fst)
    have j := d.snd.continuousAt.eventually (lt_mem_nhds e)
    exact ⟨(Mark.back_smooth (f:=fun y => param (f y)) (allowed h e) v k).congr_of_eventuallyEq
      (j.mono fun _ a => ite_eq_left a),
      (Mark.go_smooth (f:=fun y => param (f y)) (allowed h e) v k).congr_of_eventuallyEq
        (j.mono fun _ a => ite_eq_left a)⟩
  have b : (f l).2 * flatNorm (A l) < 64*scale (f l).1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp e)
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))) (mul_pos (by norm_num) h.scale_pos)
  have v : ContinuousAt (fun y => (f y).2 * flatNorm (A y)) l := by
    have := d.continuousAt
    have := k.continuousAt
    unfold flatNorm; fun_prop
  have e := v.eventually_lt ((h.smooth.continuousAt.comp (f:=fun y => (f y).1) d.fst.continuousAt).const_mul 64) b
  have r := d.fst.continuousAt.eventually h.nearby
  exact ⟨k.congr_of_eventuallyEq ((r.and e).mono fun _ u => (unchanged u.1 u.2).1),
    k.congr_of_eventuallyEq ((r.and e).mono fun _ u => (unchanged u.1 u.2).2)⟩

theorem derivative (h : Band (f l).1) (d : ContDiffAt ℝ ∞ f l) (k : ContDiffAt ℝ ∞ A l) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ (unwind (f y)) (A y)) l := by
  apply ContDiffAt.fderiv (f:=fun y => unwind (f y)) _ k (n:=∞) (by simp)
  exact (regular (f:=f ∘ Prod.fst) (A:=Prod.snd) (l:=(l,A l)) h (d.comp _ contDiffAt_fst)
    contDiffAt_snd).1

theorem inj (h : Band p.1) (q : C2) :
    Function.Injective (fderiv ℝ (unwind p) q) := by
  have f : ContDiffAt ℝ ∞ (unwind p) q :=
    (regular (f:=fun _ => p) (A:=id) h contDiffAt_const contDiffAt_id).1
  have g : ContDiffAt ℝ ∞ (wind p) (unwind p q) :=
    (regular (f:=fun _ => p) (A:=id) h contDiffAt_const contDiffAt_id).2
  have e : wind p ∘ unwind p = id := funext fun _ => (inverse h _).2
  have j := fderiv_comp q (g.differentiableAt (by simp)) (f.differentiableAt (by simp))
  rw [e,fderiv_id] at j
  exact Function.LeftInverse.injective (g:=fderiv ℝ (wind p) (unwind p q))
    (fun x => DFunLike.congr_fun j.symm x)

end Ricci5.Twisted
