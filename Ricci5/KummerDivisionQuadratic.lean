import Ricci5.KummerDivisionDifference

/-! # Division by a small parameter to first and second order -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Division

open MeasureTheory Metric
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {t : ℝ} {f : E × ℝ → V}

variable [FiniteDimensional ℝ E]

variable [CompleteSpace V]

def twice (f : E × ℝ → V) := split (split f)

omit [CompleteSpace V] in
theorem smooth_twice (h : ContDiffAt ℝ ∞ f (x,0)) : ContDiffAt ℝ ∞ (twice f) (x,0) :=
  smooth_split (smooth_split h)

omit [FiniteDimensional ℝ E] in
theorem first (h : ContDiffAt ℝ ∞ f (x,0))
    (d : ∀ᶠ y in 𝓝 x, f (y,0) = 0) :
    ∀ᶠ p : E × ℝ in 𝓝 (x,0), f p = p.2 • split f p := by
  filter_upwards [factor (h.of_le (by simp)),continuousAt_fst.tendsto.eventually d] with p a b
  rwa [b,sub_zero] at a

theorem second (h : ContDiffAt ℝ ∞ f (x,0))
    (d : ∀ᶠ y in 𝓝 x, f (y,0) = 0)
    (e : ∀ᶠ y in 𝓝 x, fderiv ℝ f (y,0) (0,1) = 0) :
    ∀ᶠ p : E × ℝ in 𝓝 (x,0), f p = p.2^2 • twice f p := by
  have g := first (smooth_split h) (e.mono fun _ r => (split_at _ _).trans r)
  filter_upwards [first h d,g] with p a b
  rw [a,b,smul_smul,sq]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace V] in
theorem even_zero (h : DifferentiableAt ℝ f (x,0))
    (e : ∀ᶠ r : ℝ in 𝓝 0, f (x,r) = f (x,-r)) :
    fderiv ℝ f (x,0) (0,1) = 0 := by
  have a := h.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id' 0))
  have d : HasDerivAt (fun r => f (x,r)) (fderiv ℝ f (x,0) (0,1)) 0 := a
  have j := d
  conv at j => arg 3; rw [←neg_zero (G:=ℝ)]
  have l := j.scomp 0 (show HasDerivAt (fun r : ℝ => -r) (-1) 0 from (hasDerivAt_id' 0).neg)
  have k := d.unique (l.congr_of_eventuallyEq e)
  have e' : (2:ℝ) • fderiv ℝ f (x,0) (0,1) = 0 := by
    rw [two_smul,←eq_neg_iff_add_eq_zero]
    simpa only [neg_smul,one_smul] using k
  exact (smul_eq_zero.mp e').resolve_left (by norm_num)

end Ricci5.Division
