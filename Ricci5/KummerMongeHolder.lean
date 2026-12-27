import Ricci5.KummerMongePhysicalNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Two-point control of the quadratic Monge--Ampère error in physical
frames. The same numerical constant works on every shell and cap. -/
noncomputable section
open Set
open scoped Manifold
namespace Ricci5.Kummer.Forms

def entryBilinear (A B : FormEntries) : ℝ :=
  A 0 1*B 2 3-A 0 2*B 1 3+A 0 3*B 1 2

theorem entryBilinear_bound (A B : FormEntries) :
    |entryBilinear A B| ≤ 3*‖A‖*‖B‖ := by
  have entry (T : FormEntries) (i j : Fin 4) : |T i j|≤‖T‖ :=
    (norm_le_pi_norm (T i) j).trans (norm_le_pi_norm T i)
  have term (i j k l : Fin 4) : |A i j*B k l|≤‖A‖*‖B‖ := by
    rw [abs_mul]; exact mul_le_mul (entry A i j) (entry B k l) (abs_nonneg _) (norm_nonneg _)
  unfold entryBilinear
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  linarith only [term 0 1 2 3,term 0 2 1 3,term 0 3 1 2]

theorem entryPf_two_point (A B C D : FormEntries) :
    |(entryPf A-entryPf B)-(entryPf C-entryPf D)| ≤
      3*((‖A‖+‖D‖)*‖(A-B)-(C-D)‖+‖C-D‖*‖A-C‖+‖A-B‖*‖B-D‖) := by
  let X := (A-B)-(C-D)
  have decomp : (entryPf A-entryPf B)-(entryPf C-entryPf D)=
      entryBilinear X A+entryBilinear (C-D) (A-C)+entryBilinear (B-D) (A-B)+entryBilinear D X := by
    simp only [entryPf,entryBilinear,X,Pi.sub_apply]; ring
  rw [decomp]
  calc
    _ ≤ |entryBilinear X A|+|entryBilinear (C-D) (A-C)|+|entryBilinear (B-D) (A-B)|+|entryBilinear D X| := by
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 3*‖X‖*‖A‖+3*‖C-D‖*‖A-C‖+3*‖B-D‖*‖A-B‖+3*‖D‖*‖X‖ :=
      add_le_add (add_le_add (add_le_add (entryBilinear_bound ..) (entryBilinear_bound ..))
        (entryBilinear_bound ..)) (entryBilinear_bound ..)
    _ = _ := by dsimp [X]; ring

/-- If two Hessian fields and their difference have scaled Hölder bounds,
the determinant difference inherits a bound linear in the difference.
Here h is the scaled distance to the Hölder power. -/
theorem entryPf_holder {A B C D : FormEntries} {M K m k h : ℝ}
    (hM : 0≤M) (hm : 0≤m)
    (ha : ‖A‖≤M) (hd : ‖D‖≤M) (hab : ‖A-B‖≤m) (hcd : ‖C-D‖≤m)
    (hac : ‖A-C‖≤K*h) (hbd : ‖B-D‖≤K*h) (hdiff : ‖(A-B)-(C-D)‖≤k*h) :
    |(entryPf A-entryPf B)-(entryPf C-entryPf D)| ≤ 6*(M*k+m*K)*h := by
  apply (entryPf_two_point A B C D).trans
  have t := mul_le_mul (add_le_add ha hd) hdiff (norm_nonneg _) (add_nonneg hM hM)
  have v := mul_le_mul hcd hac (norm_nonneg _) hm
  have w := mul_le_mul hab hbd (norm_nonneg _) hm
  linarith only [t,v,w]

end Ricci5.Kummer.Forms
