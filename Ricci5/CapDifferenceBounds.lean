import Ricci5.CapHeatPrimitives

/-! Quantitative finite-difference bounds without differentiating the PDE. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.CapHeat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g k : ℝ → E} {A B T : ℝ}


theorem line_lipschitz (p : ∀ y, HasDerivAt f (g y) y) (b : ∀ y, ‖g y‖≤B)
    (z h : ℝ) : ‖f (z+h)-f z‖≤B*‖h‖ := by
  simpa only [add_sub_cancel_left] using!
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=f) (f':=g) (C:=B) (fun y _ => (p y).hasDerivWithinAt)
      (fun y _ => b y) (mem_univ z) (mem_univ (z+h))

theorem axial_diff_bound (p : ∀ y, HasDerivAt f (g y) y)
    (q : ∀ y, HasDerivAt g (k y) y) (b : ∀ y, ‖k y‖≤B) (z h : ℝ) :
    ‖f (z+h+h)-f (z+h)-(f (z+h)-f z)‖≤B*‖h‖*‖h‖ := by
  apply line_lipschitz (f:=fun y => f (y+h)-f y) (g:=fun y => g (y+h)-g y)
    _ (fun y => line_lipschitz q b y h) z h
  intro y
  simpa [Function.comp_def] using!
    ((p _).scomp y ((hasDerivAt_id' y).add_const h)).sub (p y)

theorem axial_first_bound (p : ∀ y, HasDerivAt f (g y) y)
    (q : ∀ y, HasDerivAt g (k y) y)
    (u : ∀ y, ‖f y‖≤A) (b : ∀ y, ‖k y‖≤B) (z : ℝ) : ‖g z‖≤2*A+B := by
  have b0 := (norm_nonneg _).trans (b z)
  let l := fun y => f y-(y-z) • g z
  have d (y : ℝ) : HasDerivAt l (g y-g z) y := by
    simpa [l] using! (p y).sub (((hasDerivAt_id' y).sub_const z).smul_const (g z))
  have m (y : ℝ) (hy : y∈Icc z (z+1)) : ‖g y-g z‖≤B := by
    have a := line_lipschitz q b z (y-z)
    rw [show z+(y-z)=y by ring,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy.1)] at a
    exact a.trans (mul_le_of_le_one_right b0 (by linarith [hy.2]))
  have n := (convex_Icc z (z+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=l) (f':=fun y => g y-g z) (fun y _ => (d y).hasDerivWithinAt) m
    (show z∈Icc z (z+1) from ⟨le_rfl,by linarith⟩)
    (show z+1∈Icc z (z+1) from ⟨by linarith,le_rfl⟩)
  simp only [l,add_sub_cancel_left,sub_self,zero_smul,one_smul,sub_zero,norm_one,mul_one] at n
  have e := norm_sub_le (f (z+1)-f z) (f (z+1)-g z-f z)
  rw [show f (z+1)-f z-(f (z+1)-g z-f z)=g z by abel] at e
  linarith only [e,n,norm_sub_le (f (z+1)) (f z),u (z+1),u z]

end Ricci5.Kummer.CapHeat
