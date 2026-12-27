import Ricci5.KummerB4SmoothPath
import Ricci5.KummerB4Slow
import Ricci5.KummerB4ShiftScale

/-! # Two radii for the common shift coefficient -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]


theorem qstretch (l : ℝ) (x : Space X) : q (stretch l x) = l*q x := by
  simp [stretch_apply]

theorem undo {s L : ℝ} (a : 0 < s) (b : 0 < L) (x : Space X) :
    stretch (L/s) (stretch (s/L) x) = x := by
  apply space_ext
  · rw [qstretch,qstretch]
    field_simp
  simp

def Low.scale (u : Low P) (L : ℝ) : Low P :=
  (L • u.1,L^2 • u.2.1,L^2 • u.2.2)

namespace Coefficient
variable (B : Coefficient X P) (u : Low P) {s L : ℝ} (a : 0 < s) (b : 0 < L)

def scaled (s L : ℝ) : Coefficient X P :=
  (s⁻¹ • B.val,B.d.comp (stretch (L/s)),
    slot2 x y => s • B.dd (stretch (L/s) x) (stretch (L/s) y),(L^2/s) • B.dt)

theorem scaled_s (s L : ℝ) : (B.scaled s L).s (u.scale L) = (L/s) • B.s u := by
  simp only [scaled,Coefficient.s,val,Low.scale,smul_apply,map_smul,div_eq_mul_inv]
  module

theorem scaled_c (s L : ℝ) : (B.scaled s L).c (u.scale L) = (L^2/s) • B.c u := by
  simp only [scaled,c,val,Low.scale,smul_apply,map_smul,div_eq_mul_inv]
  module

include a b
theorem scaled_d (x : Space X) :
    (B.scaled s L).d (stretch (s/L) x) = B.d x := by
  simp only [scaled,d,ContinuousLinearMap.comp_apply,undo a b]

theorem scaled_dd (x y : Space X) :
    (B.scaled s L).dd (stretch (s/L) x) (stretch (s/L) y) = s • B.dd x y := by
  simp only [scaled,dd,bundle2_apply,undo a b]

theorem scaled_ds (x : Space X) :
    (B.scaled s L).ds (u.scale L) (stretch (s/L) x) = L • B.ds u x := by
  simp only [ds,bundle_apply,scaled_d B a b,qstretch]
  simp only [scaled,val,Low.scale,smul_apply,map_smul]
  match_scalars <;> first | ring1 | field_simp

theorem scaled_dc (x : Space X) :
    (B.scaled s L).dc (u.scale L) 0 (stretch (s/L) x) = L^2 • B.dc u 0 x := by
  simp only [dc,bundle_apply,scaled_d B a b,Prod.snd_zero,map_zero,smul_zero,add_zero]
  simp only [Low.scale,map_smul]
end Coefficient
end Weak

end Ricci5.Kummer.Residual
