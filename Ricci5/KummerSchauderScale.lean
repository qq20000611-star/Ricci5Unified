import Ricci5.KummerSchauderFlux
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Integrating the scale derivative up to scale one. The gradient error
is of order t^α, and the smoothed Hessian is of order t^(α−1). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric Function
namespace Ricci5.Kummer.Schauder

def HolderOn (f : E → ℝ) (S : Set E) (α J : ℝ) : Prop :=
  ∀ x∈S, ∀ y∈S, |f x-f y|≤J*‖x-y‖^α

def scaleConst (α : ℝ) (l : List I) := kernelSize l*(2:ℝ)^α
theorem scaleConst_nonneg (α : ℝ) (l : List I) : 0≤scaleConst α l :=
  mul_nonneg (kernelSize_nonneg l) (Real.rpow_nonneg (by norm_num) _)

theorem sample_mem {x o y : E} {t : ℝ} (hx : x∈closedBall o 1) (ht : t∈Icc (0:ℝ) 1)
    (hy : ‖y‖≤2) : x+t • y∈closedBall o 3 := by
  rw [mem_closedBall,dist_eq_norm] at hx ⊢
  rw [show x+t • y-o=(x-o)+t • y by abel]
  calc
    _ ≤ ‖x-o‖+‖t • y‖ := norm_add_le _ _
    _ ≤ 3 := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]; nlinarith [mul_le_mul_of_nonneg_left hy ht.1,ht.2]

theorem flux_holder {o x : E} (hx : x∈closedBall o 1) (F : I → Field) (l : List I)
    {t α J : ℝ} (ht : 0<t) (ht' : t≤1) (ha : 0≤α) (hJ : 0≤J)
    (H : ∀ i, HolderOn (F i) (closedBall o 3) α J) :
    |flux F l x t|≤scaleConst α l*J*t^(α-(l.length:ℝ)) := by
  have hx' : x∈closedBall o 3 := closedBall_subset_closedBall (by norm_num) hx
  have h := flux_bound F l x ht (M:=J*(2*t)^α) (fun i y hy => by
    have e := H i _ (sample_mem hx ⟨ht.le,ht'⟩ hy) _ hx'
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at e
    exact e.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hy ht.le]) ha) hJ))
  rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) ht.le] at h
  rw [scaleConst,Real.rpow_sub ht,Real.rpow_natCast]
  refine h.trans_eq ?_
  rw [pow_succ,div_pow,one_pow]
  field_simp [ht.ne']

private theorem increment {f g : ℝ → ℝ} {a b : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t∈Ioo a b, ∃ d e, HasDerivAt f d t ∧ HasDerivAt g e t ∧ |d|≤e) :
    |f b-f a|≤g b-g a := by
  have plus : MonotoneOn (fun x => g x+f x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hg.add hf)
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,e,hd,he,_⟩ := h t ht
      exact (he.add hd).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      obtain ⟨d,e,hd,he,hde⟩ := h t ht
      change 0≤deriv (g+f) t
      rw [(he.add hd).deriv]; linarith [neg_abs_le d,(abs_le.mp hde).1]
  have minus : MonotoneOn (fun x => g x-f x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hg.sub hf)
    · rw [interior_Icc]; intro t ht
      obtain ⟨d,e,hd,he,_⟩ := h t ht
      exact (he.sub hd).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht
      obtain ⟨d,e,hd,he,hde⟩ := h t ht
      change 0≤deriv (g-f) t
      rw [(he.sub hd).deriv]; exact sub_nonneg.mpr (le_abs_self d |>.trans hde)
  have hp := plus (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hm := minus (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp only at hp hm
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem power_increment {f : ℝ → ℝ} {a b q K : ℝ} (hab : a≤b) (ha : 0≤a) (hq : q≠0)
    (hdomain : 0<q ∨ 0<a) (hf : ContinuousOn f (Icc a b))
    (h : ∀ t∈Ioo a b, ∃ d, HasDerivAt f d t ∧ |d|≤K*t^(q-1)) :
    |f b-f a|≤K/q*(b^q-a^q) := by
  let g (s : ℝ) := K/q*s^q
  have hg : ContinuousOn g (Icc a b) := by
    apply continuousOn_const.mul
    rcases hdomain with h|h
    · exact (Real.continuous_rpow_const h.le).continuousOn
    · exact fun x hx => (Real.continuousAt_rpow_const x q (Or.inl (h.trans_le hx.1).ne')).continuousWithinAt
  have hv (t : ℝ) (ht : t∈Ioo a b) : HasDerivAt g (K*t^(q-1)) t := by
    have H := (Real.hasDerivAt_rpow_const (p:=q) (Or.inl (ha.trans_lt ht.1).ne')).const_mul (K/q)
    convert H using 1
    field_simp [hq]
  have H := increment hab hf hg (fun t ht => by
    obtain ⟨d,hd,hb⟩ := h t ht
    exact ⟨d,_,hd,hv t ht,hb⟩)
  simpa only [g,mul_sub] using H

private theorem scale_cont (g : Field) (x : E) : Continuous (avg eta g x) :=
  continuous_iff_continuousAt.mpr fun t => (scale_mean g x t).continuousAt

theorem gradient_approx {u : Field} {F : I → Field} (h : PoissonDiv u F)
    {o x : E} (hx : x∈closedBall o 1) {α J t : ℝ} (ha : 0<α) (hJ : 0≤J)
    (H : ∀ j, HolderOn (F j) (closedBall o 3) α J) (ht : t∈Icc (0:ℝ) 1) (i : I) :
    |avg eta (u.d i) x t-massEta*u.d i x|≤(scaleConst α [i]/α)*J*t^α := by
  have hp := power_increment (f:=avg eta (u.d i) x) (K:=scaleConst α [i]*J) ht.1 le_rfl ha.ne'
    (Or.inl ha) (scale_cont _ _).continuousOn (fun s hs => by
      refine ⟨_,scale_flux h [i] x hs.1,?_⟩
      simpa using flux_holder hx F [i] hs.1 (hs.2.le.trans ht.2) ha.le hJ H)
  rw [avg_zero,Real.zero_rpow ha.ne',sub_zero] at hp
  exact hp.trans_eq (by ring)

theorem unit_jet_bound {u : Field} {o x : E} (hx : x∈closedBall o 1) {U : ℝ}
    (hu : ∀ z∈closedBall o 3, |u z|≤U) (l : List I) :
    |avg eta (u.jet l) x 1|≤size (eta.jet l.reverse)*U := by
  rw [avg_jet _ _ _ (by norm_num : (1:ℝ)≠0),abs_mul,abs_pow]
  norm_num
  exact avg_bound _ u.smooth.continuous fun y hy => hu _ (sample_mem hx ⟨by norm_num,by norm_num⟩ hy)

theorem hessian_average {u : Field} {F : I → Field} (h : PoissonDiv u F)
    {o x : E} (hx : x∈closedBall o 1) {α J U t : ℝ} (ha : 0<α) (ha' : α<1) (hJ : 0≤J) (hU : 0≤U)
    (H : ∀ j, HolderOn (F j) (closedBall o 3) α J) (hu : ∀ z∈closedBall o 3, |u z|≤U)
    (ht : 0<t) (ht' : t≤1) (i j : I) :
    |avg eta ((u.d i).d j) x t|≤
      (size (eta.jet [i,j])*U+scaleConst α [j,i]/(1-α)*J)*t^(α-1) := by
  let m := avg eta ((u.d i).d j) x
  have hp := power_increment (f:=m) (K:=scaleConst α [j,i]*J) ht' ht.le (sub_ne_zero.mpr ha'.ne)
    (Or.inr ht) (scale_cont _ _).continuousOn (fun s hs => by
      refine ⟨_,scale_flux h [j,i] x (ht.trans hs.1),?_⟩
      simpa [show α-1-1=α-2 by ring] using flux_holder hx F [j,i] (ht.trans hs.1) hs.2.le ha.le hJ H)
  rw [Real.one_rpow] at hp
  have hb : |m 1|≤size (eta.jet [i,j])*U := unit_jet_bound hx hu [j,i]
  have hp' : 1≤t^(α-1) := by
    calc
      1=t^(0:ℝ) := (Real.rpow_zero t).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht ht' (by linarith)
  have hf : scaleConst α [j,i]*J/(α-1)= -(scaleConst α [j,i]/(1-α)*J) := by
    field_simp [sub_ne_zero.mpr ha'.ne,sub_ne_zero.mpr ha'.ne']; ring
  rw [hf] at hp
  change |m t|≤_
  have tri : |m t|≤|m 1|+|m 1-m t| := by
    calc
      |m t| = |m 1+ -(m 1-m t)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hpos := mul_nonneg (div_nonneg (scaleConst_nonneg α [j,i]) (sub_pos.mpr ha').le) hJ
  nlinarith [mul_le_mul_of_nonneg_left hp' (mul_nonneg (size_nonneg (eta.jet [i,j])) hU)]

end Ricci5.Kummer.Schauder
