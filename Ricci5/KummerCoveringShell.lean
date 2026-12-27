import Ricci5.KummerCoveringRadial
import Ricci5.KummerShelterModel

/-! # The normalized potential on the punctured double cover -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm Kummer.CapMetric
open Kummer.PeriodFrame
open ALE (Spin)
open AxialFamily (patch fits)
variable {v w : Spin} {x y : C2} {r s : ℝ}

def shellRadius (b : ℝ) (z : Spin × C2) :=
  Barrier.root (b^2 * magnitudeSq z.1 + flatNorm z.2^2)

theorem magnitudeSq_scale (s : ℝ) (v : Spin) :
    magnitudeSq (s • v) = s^2 * magnitudeSq v := by
  simp only [magnitudeSq,Pi.smul_apply,smul_eq_mul]
  ring

theorem root_scale (k : 0 < r) (a : ℝ) (l : 0 ≤ a) :
    Barrier.root (r^4*a) = r * Barrier.root a := by
  have m : 0 ≤ Barrier.root (r^4*a) := Real.sqrt_nonneg _
  have n : 0 ≤ Barrier.root a := Real.sqrt_nonneg _
  have e : Barrier.root (r^4*a)^4 = (r * Barrier.root a)^4 := by
    rw [Barrier.root_fourth (mul_nonneg (by positivity) l),mul_pow,Barrier.root_fourth l]
  exact (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (mul_nonneg k.le n) e.le).antisymm
    (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) m e.ge)

theorem shell_pos {b : ℝ} (k : 0 < flatNorm x) (v : Spin) :
    0 < b^2 * magnitudeSq v + flatNorm x^2 := by
  rw [magnitudeSq_eq]
  positivity

theorem shell_smooth [FlatShape] {b : ℝ} (k : 0 < flatNorm x) (v : Spin) :
    ContDiffAt ℝ ∞ (Function.uncurry shellRadius) (b,v,x) := by
  let A : ℝ × Spin × C2 → ℝ := fun z => z.1^2*magnitudeSq z.2.1 + flatNorm z.2.2^2
  have t : ContDiff ℝ ∞ A := by unfold A magnitudeSq flatNorm; fun_prop
  exact (root_smooth (shell_pos k v)).comp (b,v,x) (f:=A) t.contDiffAt

theorem shell_regular [FlatShape] {b : ℝ} (k : 0 < flatNorm x) (v : Spin) :
    ContDiffAt ℝ ∞ (shellRadius b) (v,x) :=
  (shell_smooth (b:=b) k v).comp (v,x) (f:=fun z => (b,z))
    (contDiffAt_const.prodMk contDiffAt_id)

variable [FlatShape] {d : Bool}

theorem encode_square (h : lead d x ≠ 0) :
    fibreSquare (encodeFlat d x) = flatNorm x^2 := by
  rw [←(encode_pullbacks d h).1,radiusSq_square]
  rfl

theorem encode_radius (h : lead d x ≠ 0) (v : Spin) :
    radial (v,encodeFlat d x) = shellRadius 1 (v,x) := by
  simp only [radial,shellRadius,encode_square h,one_pow,one_mul]

theorem shell_scale (k : 0 < r) (b : ℝ) (v : Spin) (x : C2) :
    shellRadius (r^2*b) (v,r • x) = r * shellRadius b (v,x) := by
  have a : 0 ≤ b^2 * magnitudeSq v + flatNorm x^2 := by rw [magnitudeSq_eq]; positivity
  simp only [shellRadius,Annular.flatNorm_scale]
  rw [←root_scale k _ a]
  congr 1
  ring

end Ricci5.Covering
