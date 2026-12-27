import Ricci5.KummerMainModelBound

/-! # The order n−1 part cancels at both events in physical coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Drift
variable {p : Params} {b : Pattern} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi}
  {c q r t M N : ℝ} {U V : Jet} {u v : Point}

variable {B : Fn}

def remainder (p : Params) (z : ℝ) (B : Fn) (U V : Jet) : Fn :=
  B * U .z - B (p.T,z) • heat p V

theorem subtract (h : Speed p B M) (e : (Pattern.pair z hz).atEvent c) (U V : Jet) :
    remainder p z B U V = (B - Speed.atCenter p B c) * U .z +
      B (p.T,c) • (U .z - orient z c • heat p V) := by
  rw [smul_sub,smul_smul,orient_odd h.odd e]
  ext u
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
    remainder,Speed.atCenter]
  ring

theorem local_remainder (h : Speed p B M) (k : ModelBound p hz U V N)
    (e : (Pattern.pair z hz).atEvent c) (x : Centre p c u) :
    Source (window p c u) (remainder p z B U V) p.α p.γ (p.ρ c u) (33*M*N) := by
  have m := h.nn
  have n := k.seed.nn
  have w := (k.seed.near c e x).first x.pos n (rect_cyl _ _ _) k.seed.deriv
  have v := (h.diff x).mul w x.pos (by positivity) (by positivity)
  rw [show 1+((p.n:ℝ)-1)=p.n by ring] at v
  have y := (k.order c e x).smul (B (p.T,c))
  rw [subtract h e]
  refine ((v.add y).mono x.pos ?_).lower x.pos x.dup (by positivity) (n_weight p)
  linarith only [mul_le_mul_of_nonneg_right (h.bound (p.T,c) p.last) n]

theorem global_remainder (h : Speed p B M) (k : ModelBound p hz U V N) :
    GlobalF p (remainder p z B U V) (33*M*N) := by
  have m := h.nn
  have n := k.seed.nn
  have w := Full.first k.seed.global zero_lt_one n (rect_strip _) k.seed.deriv
  have g := Source.mul h.global w zero_lt_one (by positivity) (by positivity)
  refine ((g.unit 0).sub (Source.smul k.top (B (p.T,z)))).mono zero_lt_one ?_
  linarith only [mul_le_mul_of_nonneg_right (h.bound (p.T,z) p.last) n,mul_nonneg m n]

theorem residual (h : Speed p B M) (k : ModelBound p hz U V N) :
    ForcingBound p (.pair z hz) (remainder p z B U V) (33*M*N) := by
  have m := h.nn
  have n := k.seed.nn
  obtain ⟨a,b⟩ := parity h k.seed
  refine ⟨by positivity,a.sub ((heat_per k.lift).smul _),?_,global_remainder h k,
    fun _ e _ x => local_remainder h k e x⟩
  intro v y t
  simp only [remainder,Pi.sub_apply,b v y t,Pi.smul_apply,heat_even k.lift v y t]

end Drift

end Ricci5.Kummer.Main
