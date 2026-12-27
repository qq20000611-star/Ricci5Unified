import Ricci5.EguchiHansonHodgeResidual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A uniform estimate across the angular singularity of the Euler frame.
The singular factor 1/sin θ is removed by vanishing at both poles. -/
noncomputable section
open Set MeasureTheory
namespace Ricci5.EguchiHanson.Link

theorem two_poles {f g : ℝ → ℝ} {C : ℝ} (hc : 0≤C) (north : f 0=0) (south : f Real.pi=0)
    (d : ∀ x∈polar, HasDerivAt f (g x) x) (b : ∀ x∈polar, ‖g x‖≤C)
    (x : ℝ) (hx : x∈polar) : |f x|≤(C*Real.pi/2)*Real.sin x := by
  have lip (y : ℝ) (hy : y∈polar) (h : f y=0) : |f x|≤C*|x-y| := by
    have e := (convex_Icc (0:ℝ) Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (d z hz).hasDerivWithinAt) b hy hx
    simpa only [h,sub_zero,Real.norm_eq_abs] using e
  have est (t : ℝ) (p : 0≤t) (q : t≤Real.pi/2) : C*t≤C*Real.pi/2*Real.sin t := by
    have z := Real.mul_le_sin p q
    have hp := Real.pi_pos
    have a : t≤Real.pi/2*Real.sin t := by field_simp at z ⊢; linarith
    linarith only [mul_le_mul_of_nonneg_left a hc]
  by_cases m : x≤Real.pi/2
  · have l := lip 0 ⟨le_rfl,Real.pi_pos.le⟩ north
    rw [sub_zero,abs_of_nonneg hx.1] at l
    exact l.trans (est x hx.1 m)
  · have l := lip Real.pi ⟨Real.pi_pos.le,le_rfl⟩ south
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.2)] at l
    have e := est _ (sub_nonneg.mpr hx.2) (by linarith)
    rw [Real.sin_pi_sub] at e
    exact l.trans e

def poleDiff (u : Family) (z : ℝ × Angle) :=
  u z.1 1 z.2-Real.cos z.2.1*u z.1 2 z.2

def poleDiffX (u : Family) (z : ℝ × Angle) :=
  dx (u z.1 1) z.2-(-Real.sin z.2.1*u z.1 2 z.2+Real.cos z.2.1*dx (u z.1 2) z.2)

variable {u b : Family}

theorem StripJets.bounded (h : StripJets u b) :
    ∃ M : ℝ, 0≤M ∧ ∀ z∈strip, |u z.1 0 z.2|≤M ∧ |u z.1 2 z.2|≤M ∧
      |poleDiff u z|≤M*Real.sin z.2.1 := by
  have c : ContinuousOn (fun z : ℝ × Angle => z.2.1) strip := continuous_snd.fst.continuousOn
  have cg : ContinuousOn (poleDiffX u) strip :=
    (h.x 1).sub ((((Real.continuous_sin.comp_continuousOn c).neg.mul (h.joint 2))).add ((Real.continuous_cos.comp_continuousOn c).mul (h.x 2)))
  have comp : IsCompact strip := isCompact_Icc.prod compact_box
  obtain ⟨K,bK⟩ := comp.exists_bound_of_continuousOn cg
  obtain ⟨M,bM⟩ := comp.exists_bound_of_continuousOn (h.joint 0)
  obtain ⟨N,bN⟩ := comp.exists_bound_of_continuousOn (h.joint 2)
  let L := |K| *Real.pi/2
  have hl : 0≤L := by unfold L; positivity
  refine ⟨|M|+|N|+L,by positivity,?_⟩
  rintro ⟨s,t,p,q⟩ hs
  have r := h.smooth s hs.1
  have hp : p∈az := hs.2.2.1
  have hq : q∈az := hs.2.2.2
  have both (x) (hx : x∈({0,Real.pi} : Set ℝ)) : poleDiff u (s,x,p,q)=0 :=
    sub_eq_zero.mpr (r.pole _ hp _ hq x hx)
  have d (x) (hx : x∈polar) : HasDerivAt (fun y => poleDiff u (s,y,p,q)) (poleDiffX u (s,x,p,q)) x := by
    have m : (x,p,q)∈box := ⟨hx,hp,hq⟩
    exact (r.x 1 _ m).sub ((Real.hasDerivAt_cos x).mul (r.x 2 _ m))
  have e := two_poles (abs_nonneg K) (both 0 (by simp)) (both Real.pi (by simp)) d
    (fun y hy => (bK (s,y,p,q) ⟨hs.1,hy,hp,hq⟩).trans (le_abs_self _)) t hs.2.1
  refine ⟨?_,?_,?_⟩
  · rw [←Real.norm_eq_abs]
    exact (bM _ hs).trans (by linarith [le_abs_self M,abs_nonneg N])
  · rw [←Real.norm_eq_abs]
    exact (bN _ hs).trans (by linarith [le_abs_self N,abs_nonneg M])
  · exact e.trans (mul_le_mul_of_nonneg_right (by change L≤_; linarith [abs_nonneg M,abs_nonneg N])
      (Real.sin_nonneg_of_mem_Icc hs.2.1))

end Ricci5.EguchiHanson.Link
