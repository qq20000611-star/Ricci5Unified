import Ricci5.KummerMarkSmoothSplice

/-! # Factorization through the small parameter at every exterior scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Kummer.EHBolt
variable [FlatShape]

def profile (u : ℝ × ℝ × Point) :=
  Radial.cutoff (u.1 * flatNorm u.2.2.2.1) • tail u.2

variable {S : ℝ}

theorem factor (h : Band v) (k : 0 < r) (m : 0 < b)
    (d : 2*magnitude (b • v) < flatNorm (r • x)) (S : ℝ) (w : Spin) (j : C2) :
    let ε := magnitude (b • v)^2/r^4
    let u := profile (r^2/S,ε,v,x,j,w)
    verticalMetric S (b • v) (r • x) j j - flatNorm j = ε * u.1 ∧
    connection S (b • v) (r • x) (b • w) = (ε*r) • u.2 := by
  have q := (h.rescale m).metric_tail k d j
  have z := (h.rescale m).vector_tail k d (b • w)
  have e : fraction S (r • x) = Radial.cutoff (r^2/S * flatNorm x) := by
    rw [fraction,Annular.flatNorm_scale,div_mul_eq_mul_div]
  simp only [profile,tail,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,metricTail,vectorTail]
  rw [metricTail,lift_scale _ m] at q
  rw [vectorTail,lift_scale _ m,spin_scale v w m] at z
  constructor
  · simp only [verticalMetric,add_apply,smul_apply,smul_eq_mul,marked_diag,euclid_diag,e]
    rw [sub_eq_iff_eq_add.mp q]
    ring
  · change fraction S (r • x) • generator (b • v) (b • w) (r • x) = _
    rw [e,z,smul_comm]

def fixedWindow (R : ℝ) := Icc (0:ℝ) R ×ˢ Icc (0:ℝ) 1 ×ˢ window Annular.centers

theorem profile_bounds (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ fixedWindow R, ‖iteratedFDeriv ℝ n profile z‖ ≤ C := by
  apply bounded (isCompact_Icc.prod (isCompact_Icc.prod (window_compact Annular.centers_compact)))
  intro z k
  have i : 0 < flatNorm z.2.2.2.1 := (by norm_num : (0:ℝ) < 1/2).trans_le k.2.2.2.1.1
  have a : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × Point => Radial.cutoff (y.1 * flatNorm y.2.2.2.1)) z :=
    Radial.cutoff_smooth.contDiffAt.comp _ (f:=fun y : ℝ × ℝ × Point => y.1 * flatNorm y.2.2.2.1)
      (by unfold flatNorm; fun_prop)
  apply a.smul
  exact tail_smooth (f:=fun z : ℝ × ℝ × Point => z.2.2.1) (A:=fun z => z.2.2.2.1)
    (g:=fun z => z.2.2.2.2.2) (B:=fun z => z.2.2.2.2.1) (c:=fun z => z.2.1) (allowed k.2.2.1)
    i k.2.1.1 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

end Ricci5.Mark
