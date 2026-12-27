import Ricci5.KummerA5Wave

/-! # Every finite past sum solves heat with one smoothed source term -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def pastSum (p : Params) (f : Fn) (N j : ℕ) (u : Point) :=
  ∑ n ∈ Finset.range N, wave p f (scale p.base n) j u

namespace Tempered
variable {p : Params} {f : Fn} {b : ℝ} (a : Tempered (lifted p f))
include a

theorem defect (d : 0 < b) (j : ℕ) (u : Point) : waveT p f b j u =
    p.a * wave p f b (j+2) u + (rim p f (b/2) j u - rim p f b j u) := by
  induction j generalizing u with
  | zero =>
    have l := a.equation d (up p u)
    rw [P,Finset.sum_eq_single_of_mem (0:Ix) (Finset.mem_univ _)
      (fun i _ h => a.transverse_eq d i h _)] at l
    simp only [waveT,wave,rim,sp,jet_nil,pow_zero,inv_one,one_mul]
    unfold dt second approx at l
    rw [sub_eq_iff_eq_add.mp l]
    ring
  | succ j ih =>
    rcases u with ⟨t,x⟩
    have h := a.waveT_space d j t x
    rw [show (fun v => waveT p f b j (t,v)) = fun v =>
      p.a * wave p f b (j+2) (t,v) + (rim p f (b/2) j (t,v) - rim p f b j (t,v))
      from funext fun _ => ih _] at h
    exact h.unique (((a.wave_space d (j+2) t x).const_mul p.a).add
      ((a.rim_space (half_pos d) j t x).sub (a.rim_space d j t x)))

theorem past_space (N j : ℕ) (t x : ℝ) :
    HasDerivAt (fun v => pastSum p f N j (t,v)) (pastSum p f N (j+1) (t,x)) x :=
  HasDerivAt.fun_sum (A:=fun n y => wave p f (scale p.base n) j (t,y))
    (fun n _ => a.wave_space (scale_pos p.base_pos n) j t x)

theorem past_time (N j : ℕ) (x : ℝ) {t : ℝ} (d : t ∈ p.I) :
    HasDerivAt (fun v => pastSum p f N j (v,x))
      (p.a * pastSum p f N (j+2) (t,x) + rim p f (scale p.base N) j (t,x)) t := by
  refine (HasDerivAt.fun_sum (A:=fun n y => wave p f (scale p.base n) j (y,x))
    (u:=Finset.range N) (fun n _ => a.wave_time (scale_pos p.base_pos n) j t x)).congr_deriv ?_
  simp only [a.defect (scale_pos p.base_pos _),←scale_succ,Finset.sum_add_distrib,
    ←Finset.mul_sum,pastSum]
  rw [Finset.sum_range_sub (fun n => rim p f (scale p.base n) j (t,x)),scale_zero,
    rim_off _ _ _ _ (show (t,x) ∈ p.strip from d),sub_zero]
end Tempered

end Ricci5.Kummer.Terminal
