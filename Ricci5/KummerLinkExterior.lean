import Ricci5.KummerLinkDiagonal

/-! Differentiation of the actual Euler one-form. The zero pair has both basis functions equal to one. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


theorem trig_deriv (w : Wave) (r : Bool) (y : ℝ → Tor) (x k : ℝ)
    (h : ∀ d, HasDerivAt (fun t => ang w.m w.n d (y t)) k x)
    (hz : w.m = 0 → w.n = 0 → k = 0) :
    HasDerivAt (fun t => trig w r (y t))
      ((if r then k else -k) * trig w (!r) (y x)) x := by
  have d := (h (phaseOf w r)).cos
  convert! d using 1
  by_cases z : w.m = 0 ∧ w.n = 0
  · simp [hz z.1 z.2]
  unfold trig waveCos phaseOf ang
  rw [ite_eq_right z, ite_eq_right z]
  cases r <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, ← add_sub_assoc, cos_sub, sin_sub, sin_pi_div_two, cos_pi_div_two] <;> ring

variable {ι : Type*} (s : Finset ι) (w : ι → Wave)

def form : Form :=
  ![fun x => synth s w false (fun i => (w i).b.A x.1) x.2,
    fun x => synth s w true (fun i => (w i).b.P x.1) x.2,
    fun x => synth s w true (fun i => (w i).b.C x.1) x.2]

theorem dy_synth (r : Bool) (a : ℝ → ι → ℝ) (x : ℝ) (y : Tor) :
    dy (fun z => synth s w r (a z.1) z.2) (x,y) =
      synth s w (!r) (fun i => a x i * (if r then ((w i).m : ℝ) else -((w i).m : ℝ))) y := by
  apply HasDerivAt.deriv
  unfold synth
  refine HasDerivAt.fun_sum (A := fun i t => a x i * trig (w i) r (t,y.2)) ?_
  intro i _
  have h := trig_deriv (w i) r (fun t => (t,y.2)) y.1 (w i).m
    (fun d => by
      unfold ang
      simpa using ((((hasDerivAt_id' y.1).const_mul ((w i).m:ℝ)).add_const
        (((w i).n:ℝ)*y.2)).add_const d)) (by simp_all)
  simpa only [← mul_assoc] using h.const_mul (a x i)

theorem dz_synth (r : Bool) (a : ℝ → ι → ℝ) (x : ℝ) (y : Tor) :
    dz (fun z => synth s w r (a z.1) z.2) (x,y) =
      synth s w (!r) (fun i => a x i * (if r then ((w i).n : ℝ) else -((w i).n : ℝ))) y := by
  apply HasDerivAt.deriv
  unfold synth
  refine HasDerivAt.fun_sum (A := fun i t => a x i * trig (w i) r (y.1,t)) ?_
  intro i _
  have h := trig_deriv (w i) r (fun t => (y.1,t)) y.2 (w i).n
    (fun d => by
      unfold ang
      simpa using ((((hasDerivAt_id' y.2).const_mul ((w i).n:ℝ)).const_add
        (((w i).m:ℝ)*y.1)).add_const d)) (by simp_all)
  simpa only [← mul_assoc] using h.const_mul (a x i)

theorem dx_synth (a : ℝ → ι → ℝ) (d : ι → ℝ) (x : ℝ) (y : Tor)
    (hd : ∀ i, HasDerivAt (fun t => a t i) (d i) x) :
    dx (fun z => synth s w true (a z.1) z.2) (x,y) = synth s w true d y := by
  apply HasDerivAt.deriv
  unfold synth
  exact HasDerivAt.fun_sum (A := fun i t => a t i * trig (w i) true y)
    (A' := fun i => d i * trig (w i) true y) (fun i _ => (hd i).mul_const _)


end Ricci5.EguchiHanson.Link.Mode
