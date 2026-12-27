import Ricci5.KummerB4Anisotropic

/-! # Exact parabolic homogeneity of the low path slots -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


namespace Coefficient
variable (B : Coefficient X P) (u : Low P) {s L : ℝ} (a : 0 < s) (b : 0 < L)
include a b

theorem scaled_second (x y : Space X) :
    ((B.scaled s L).shift (u.scale L) 0).dd (stretch (s/L) x) (stretch (s/L) y) =
      (s*L) • (B.shift u 0).dd x y := by
  simp only [shift,Shift.dd,bundle2_apply,scaled_dd B a b,scaled_d B a b,qstretch,
    Prod.fst_zero,map_zero,smul_zero,add_zero,Low.scale,map_smul,smul_apply]
  match_scalars <;> first | ring1 | field_simp

theorem scaled_shift :
    ((B.scaled s L).shift (u.scale L) 0).slow (s/L) = (B.shift u 0).dilate s := by
  apply Prod.ext
  · change (s/L) • (B.scaled s L).s (u.scale L) = B.s u
    rw [scaled_s,smul_smul,show s/L*(L/s) = 1 by field_simp,one_smul]
  apply Prod.ext
  · apply ContinuousLinearMap.ext; intro x
    change (s/L) • (B.scaled s L).ds (u.scale L) (stretch (s/L) x) = s • B.ds u x
    rw [scaled_ds B u a b,smul_smul,div_mul_cancel₀ _ b.ne']
  apply ContinuousLinearMap.ext; intro x
  apply ContinuousLinearMap.ext; intro y
  change (s/L) • ((B.scaled s L).shift (u.scale L) 0).dd (stretch (s/L) x) (stretch (s/L) y) = _
  rw [scaled_second B u a b,smul_smul,show s/L*(s*L) = s^2 by field_simp]
  rfl

omit a b in
theorem scaled_mixed :
    (B.scaled s L).mixed (u.scale L) = (L^3/s) • B.mixed u := by
  simp only [mixed,scaled_s,scaled_c]
  simp only [scaled,d,dt,Low.scale,ContinuousLinearMap.comp_apply,smul_apply,map_smul,
    stretch_axis,stretch_up]
  match_scalars <;> ring1

theorem mixed_dilate :
    (s/L)^2 • ((s/L) • (B.scaled s L).mixed (u.scale L)) = s^2 • B.mixed u := by
  rw [scaled_mixed B u (s:=s) (L:=L),smul_smul,smul_smul]
  congr 1
  field_simp

theorem motion_dilate :
    (s/L)^2 • (B.scaled s L).c (u.scale L) = s • B.c u := by
  rw [scaled_c,smul_smul]
  congr 1
  field_simp

theorem dc_dilate :
    (s/L)^2 • ((B.scaled s L).dc (u.scale L) 0).comp (stretch (s/L)) =
      s^2 • B.dc u 0 := by
  apply ContinuousLinearMap.ext; intro x
  rw [smul_apply,smul_apply,ContinuousLinearMap.comp_apply,scaled_dc B u a b x,smul_smul]
  congr 1
  field_simp
end Coefficient
end Weak

end Ricci5.Kummer.Residual
