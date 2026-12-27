import Ricci5.KummerCoveringTwist

/-! # Scaling the punctured-cover potential through the cutoff region -/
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
open Still (stop)
open Shelter (base modelAt)
variable [FlatShape] {d : Bool} {b η : ℝ}

open Kummer.Radial (cutoff cutoff_inner cutoff_smooth)

def capped (a b : ℝ) (z : Spin × C2) :=
  cutoff ((a * flatNorm z.2)^2) * shellRadius b z

def punctured := capped (1/patch) 1

omit [FlatShape] in
theorem capped_zero (b : ℝ) : capped 0 b = shellRadius b := by
  funext z
  simp only [capped,zero_mul,zero_pow (by norm_num : 2 ≠ 0),cutoff_inner zero_le_one,one_mul]

theorem capped_smooth (k : 0 < flatNorm x) (v : Spin) (a b : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun y : ℝ × ℝ => capped y.1 y.2)) ((a,b),v,x) := by
  let f : (ℝ × ℝ) × Spin × C2 → ℝ := fun p => (p.1.1 * flatNorm p.2.2)^2
  have c : ContDiff ℝ ∞ f := by unfold f flatNorm; fun_prop
  have j := (shell_smooth (b:=b) k v).comp ((a,b),v,x)
    (f:=fun p : (ℝ × ℝ) × Spin × C2 => (p.1.2,p.2))
    (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  exact (cutoff_smooth.comp c).contDiffAt.mul j

theorem capped_regular (k : 0 < flatNorm x) (v : Spin) (a b : ℝ) :
    ContDiffAt ℝ ∞ (capped a b) (v,x) :=
  (capped_smooth k v a b).comp (v,x) (f:=fun z => ((a,b),z))
    (contDiffAt_const.prodMk contDiffAt_id)

theorem punctured_agrees (j : lead d x ≠ 0) (b₀ : Tip) (v : Spin) :
    punctured (v,x) = localValue (.cap b₀ d) (v,encodeFlat d x) := by
  rw [punctured,capped,localValue,CapRead.keep,encode_square j,encode_radius j]
  simp only [one_div,inv_mul_eq_div,div_pow]

theorem shell_match (k : 0 < r) (b : ℝ) (v : Spin) (x : C2) :
    shellRadius 1 ((r^2*b) • v,r • x) = r * shellRadius b (v,x) := by
  rw [←shell_scale k]
  simp only [shellRadius,magnitudeSq_scale,one_pow,one_mul]

theorem cut_match (k : 0 < r) (b : ℝ) (v : Spin) (x : C2) :
    r * capped (r^2/patch) b (v,x) = punctured ((r^2*b) • v,r • x) := by
  simp only [capped,punctured,shell_match k,Annular.flatNorm_scale]
  rw [mul_left_comm r]
  congr 3
  ring

end Ricci5.Covering
