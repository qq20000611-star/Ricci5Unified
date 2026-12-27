import Ricci5.KummerA2RoughSolution

/-! # Input of parabolic order one plus a fraction on the closed slab -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure Regular (T a M : ℝ) (F : Field) (G : Ix → Field) : Prop where
  frac : Fraction a
  nn : 0 ≤ M
  spatial : ∀ i t, t ∈ Icc 0 T → Spatial i F (G i) t
  sup : Bdd (slab T) F M
  tick : Tick (slab T) F (1+a) M
  gradient : ∀ i, Bdd (slab T) (G i) M
  derivative : ∀ i, Osc (slab T) (G i) a M

variable {T a M : ℝ} {F : Field} {G : Ix → Field}

namespace Regular
variable (f : Regular T a M F G)
include f

theorem osc : Osc (slab T) F a (6*M) := by
  intro z x y l h r j
  have c := f.nn
  have p := f.frac.pos
  rcases le_total h 1 with u|u
  · have v := space_mean (fun i => f.spatial i _ l) c j.space
      (fun i v _ => f.gradient i (y.1,v) l)
    rw [Prod.mk.eta] at v
    have b : (y.1,z.2) ∈ slab T := l
    have t := f.tick x b r ⟨by simpa using r.le,j.time⟩ rfl
    have a₁ : h ≤ h^a := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge r u f.frac.lt.le
    have a₂ := Real.rpow_le_rpow_of_exponent_ge r u (show a ≤ 1+a by linarith)
    apply (abs_sub_le _ (F (y.1,z.2)) _).trans
    linarith [mul_le_mul_of_nonneg_left a₁ c,mul_le_mul_of_nonneg_left a₂ c]
  apply (abs_sub _ _).trans
  nlinarith [f.sup z x,f.sup y l,Real.one_le_rpow u p.le]

theorem rough : Rough T a (6*M) (extend T F) :=
  extend_rough f.frac (by linarith [f.nn]) (f.sup.mono (by linarith [f.nn])) f.osc
theorem diff (i : Ix) : Rough T a M (extend T (G i)) :=
  extend_rough f.frac f.nn (f.gradient i) (f.derivative i)

theorem extended (i : Ix) : Along (some i) (extend T F) (extend T (G i)) := by
  apply ext_along
  intro z x
  simp only [space_line]
  exact f.spatial i _ x z.2
end Regular

end Ricci5.Kummer.AxisHeat
