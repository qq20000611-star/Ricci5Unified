import Ricci5.KummerSchauderKernel
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A derivative in the first parameter is obtained by evaluating the
joint Fréchet derivative on one fixed vector. The resulting slope is
jointly C¹ in the parameter, the other data and the chart coordinate. -/
open Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder

theorem parametric_slope {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (ℝ × X) × E → V} {p : (ℝ × X) × E} (hf : ContDiffAt ℝ 2 F p) :
    HasDerivAt (fun b => F ((b,p.1.2),p.2))
      (deriv (fun b => F ((b,p.1.2),p.2)) p.1.1) p.1.1 ∧
    ContDiffAt ℝ 1 (fun z : (ℝ × X) × E => deriv (fun b => F ((b,z.1.2),z.2)) z.1.1) p := by
  let e : (ℝ × X) × E := ((1,0),0)
  have along (z : (ℝ × X) × E) (hz : ContDiffAt ℝ 2 F z) :
      HasDerivAt (fun b => F ((b,z.1.2),z.2)) (fderiv ℝ F z e) z.1.1 := by
    have line : HasDerivAt (fun b : ℝ => ((b,z.1.2),z.2)) e z.1.1 :=
      ((hasDerivAt_id z.1.1).prodMk (hasDerivAt_const _ z.1.2)).prodMk (hasDerivAt_const _ z.2)
    exact (hz.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z.1.1 line
  refine ⟨(along p hf).differentiableAt.hasDerivAt,?_⟩
  have smooth : ContDiffAt ℝ 1 (fun z => fderiv ℝ F z e) p :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  apply smooth.congr_of_eventuallyEq
  filter_upwards [hf.eventually (by norm_num)] with z hz
  exact (along z hz).deriv

end Ricci5.Kummer.RealGeometry
