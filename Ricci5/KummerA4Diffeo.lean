import Ricci5.KummerA4Motion

/-! # A reflection-equivariant orientation-preserving smooth diffeomorphism of the circle -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

namespace Motion

variable {φ : Motion}

theorem equivariant (f : Cutoff φ.z r φ.χ) (t x : ℝ) :
    φ.pos (t,x+2*Real.pi) = φ.pos (t,x) + 2*Real.pi := by
  simp only [pos,f.periodic x]; ring

theorem odd (f : Cutoff φ.z r φ.χ) (t x : ℝ) : φ.pos (t,-x) = -φ.pos (t,x) := by
  simp [pos,f.odd]; ring

theorem smooth (f : Cutoff φ.z r φ.χ) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => φ.pos (t,x)) :=
  contDiff_id.add (f.smooth.mul (show ContDiff ℝ ∞ (fun _ : ℝ => φ.b t-φ.z) from contDiff_const))

theorem surj (f : Cutoff φ.z r φ.χ) (t : ℝ) :
    Function.Surjective (fun x => φ.pos (t,x)) := by
  obtain ⟨C,d,h⟩ := per_bound f.periodic f.smooth.continuous
  let R := C * |φ.b t-φ.z|
  have k : 0 ≤ R := by unfold R; positivity
  have l (x) : |φ.pos (t,x)-x| ≤ R := by
    simp only [pos,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
  intro y
  obtain ⟨x,_,e⟩ := intermediate_value_Icc (by linarith : y-R ≤ y+R)
    (smooth f t).continuous.continuousOn (show y ∈ Icc _ _ from
      ⟨by linarith [(abs_le.mp (l (y-R))).2],by linarith [(abs_le.mp (l (y+R))).1]⟩)
  exact ⟨x,e⟩

structure Diffeo (φ : Motion) (t : ℝ) : Prop where
  orient : ∀ x, 0 < φ.D (t,x)
  equivariant : ∀ x, φ.pos (t,x+2*Real.pi) = φ.pos (t,x)+2*Real.pi
  odd : ∀ x, φ.pos (t,-x) = -φ.pos (t,x)
  inverse : ∃ F : ℝ ≃ₜ ℝ, (∀ x, F x = φ.pos (t,x)) ∧ ContDiff ℝ ∞ (F : ℝ → ℝ) ∧
    ContDiff ℝ ∞ (F.symm : ℝ → ℝ) ∧ (∀ x, F.symm (-x) = -F.symm x) ∧
    ∀ x, F.symm (x+2*Real.pi) = F.symm x + 2*Real.pi

theorem diffeo (f : Cutoff φ.z r φ.χ) (h : ∀ x, 0 < φ.D (t,x)) : Diffeo φ t := by
  let g := fun x => φ.pos (t,x)
  have i : StrictMono g := strictMono_of_deriv_pos fun x => (spatial φ f t x).deriv.symm ▸ h x
  let F := (i.orderIsoOfSurjective g (surj f t)).toHomeomorph
  have a : ContDiff ℝ ∞ (F : ℝ → ℝ) := smooth f t
  refine ⟨h,equivariant f t,odd f t,F,fun _ => rfl,a,
    F.contDiff_symm_deriv (f':=fun x => φ.D (t,x)) (fun x => (h x).ne') (φ.spatial f t) a,?_,?_⟩
  · intro x; apply F.injective
    rw [F.apply_symm_apply,show F (-F.symm x) = -F (F.symm x) from odd f t _,F.apply_symm_apply]
  intro x; apply F.injective
  rw [F.apply_symm_apply,show F (F.symm x+2*Real.pi) = F (F.symm x)+2*Real.pi
    from equivariant f t _,F.apply_symm_apply]

end Motion

end Anchor

end Ricci5.Kummer.Terminal
