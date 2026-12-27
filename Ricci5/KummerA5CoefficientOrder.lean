import Ricci5.KummerA5ParityData

/-! # Scaled Hölder control from a vanishing value and bounds on the two partials -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {f g h : Fn} {q r M c : ℝ}

theorem sources_to_local (m : 0 ≤ M)
    (a : ∀ r : ℝ, 0 < r → r ≤ 2 → Source (patch p c r) f p.α q r M) :
    LocalF p c f q (M * 2^q) := by
  intro u d
  have e := d.pos
  have b := (a _ (by linarith : 0 < 2*p.ρ c u) (by linarith [d.dup])).restrict d.box
  constructor
  · rw [mul_assoc,←Real.mul_rpow (by norm_num) e.le]; exact b.sup
  apply b.osc.mono
  rw [Real.mul_rpow (by norm_num) e.le,←mul_assoc]
  gcongr
  · norm_num
  linarith [p.holder.pos]

theorem coefficient_source (s : Spatial p f g) (t : Temporal p f h)
    (l : f (event p c) = 0) (m : 0 ≤ M) (d : 0 < r)
    (b : Bdd (patch p c r) g (M*r^(q-1))) (a : Bdd (patch p c r) h (M*r^(q-2))) :
    Source (patch p c r) f p.α q r (2*(0+M+M)) := by
  have i := descend_step d m m q s t (L:=0) (c:=c) (by rw [l,abs_zero,zero_mul]) b a
  refine ⟨i.mono (by gcongr; linarith),osc_step d (by positivity) p.holder
    (rect_patch _ _ _) s t i (b.mono ?_) (a.mono ?_)⟩ <;> gcongr <;> linarith

theorem linear_axial (s : Spatial p f g) (l : ∀ t ∈ p.I, f (t,0) = 0)
    (m : 0 ≤ M) (a : Bdd (patch p 0 2) g M) (d : 0 < r) (w : r ≤ 2) :
    Bdd (patch p 0 r) f (M*r) := by
  intro u v
  have i : Box p 0 r (u.1,0) := ⟨v.mem,by simpa using d.le,v.past⟩
  have b := (rect_patch p 0 2).space (i.inc w) (v.inc w) s a
  simp only [l _ v.mem,Prod.mk.eta,sub_zero] at b
  exact b.trans (mul_le_mul_of_nonneg_left (by simpa using v.space) m)

theorem even_order (a : ContDiffOn ℝ ∞ f p.strip) (e : evenOn p f)
    (z : f (event p 0) = 0) : ∃ M, 0 ≤ M ∧ LocalF p 0 f 2 M := by
  obtain ⟨A,i,v⟩ := continuous_bound (smooth_axis (smooth_axis a)).continuousOn 0
  obtain ⟨B,j,w⟩ := continuous_bound (smooth_time a).continuousOn 0
  refine ⟨_,mul_nonneg (by positivity : 0 ≤ 2*(0+(A+B)+(A+B))) (by positivity),
    sources_to_local (by positivity) ?_⟩
  intro r d l
  apply coefficient_source (spatial_smooth a) (temporal_smooth a) z (by positivity) d
  · rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one]
    exact linear_axial (spatial_smooth (smooth_axis a)) (fun _ => parity_zero e (spatial_smooth a))
      (by positivity) (v.mono (by linarith)) d l
  rw [sub_self,Real.rpow_zero,mul_one]
  exact (w.restrict (fun _ x => x.inc l)).mono (by linarith)

theorem odd_order (a : ContDiffOn ℝ ∞ f p.strip) (e : oddOn p f) :
    ∃ M, 0 ≤ M ∧ LocalF p 0 f 1 M := by
  obtain ⟨A,i,v⟩ := continuous_bound (smooth_axis a).continuousOn 0
  obtain ⟨B,j,w⟩ := continuous_bound (smooth_time a).continuousOn 0
  refine ⟨_,mul_nonneg (by positivity : 0 ≤ 2*(0+(A+2*B)+(A+2*B))) (by positivity),
    sources_to_local (by positivity) ?_⟩
  intro r d l
  apply coefficient_source (spatial_smooth a) (temporal_smooth a) (e.zero p.last) (by positivity) d
  · rw [sub_self,Real.rpow_zero,mul_one]
    exact (v.restrict (fun _ x => x.inc l)).mono (by linarith)
  rw [show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one,←div_eq_mul_inv]
  exact (w.restrict (fun _ x => x.inc l)).mono ((le_div_iff₀ d).mpr (by nlinarith))

end Ricci5.Kummer.Terminal
