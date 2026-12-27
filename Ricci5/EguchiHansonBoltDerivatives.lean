import Ricci5.EguchiHansonBoltExtension

/-! The directional derivative of the rescaled flux in the normal
coordinate is exactly 2s times its Euler derivative. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a S : ℝ}

variable {V W : VField} {y : EulerShell}

theorem expand_radial (a : ℝ) (z : Space4) (t : ℝ) :
    expandPoint a (vary z 0 t)=vary (expandPoint a z) 0 (normalR a t) := by
  funext k; fin_cases k <;> rfl

theorem expand_angular (a : ℝ) (z : Space4) (t : ℝ) (i : Fin 3) :
    expandPoint a (vary z i.succ t)=vary (expandPoint a z) i.succ t := by
  funext k; fin_cases i <;> fin_cases k <;> rfl

theorem vary_cont (z : Space4) (p : Fin 4) : Continuous (vary z p) := by
  apply continuous_pi
  intro k
  by_cases e : k=p
  · subst k; simp [vary]; exact continuous_id
  · simp [vary,e]; exact continuous_const

theorem scaled_derivative (ha : 0<a) (m : y∈regularBox a) (v : VD V (coords y))
    (e : AgreesOnBox a V W) (d : ∀ k, ContDiff ℝ 1 (fun z => W z k)) (p : Fin 4) :
    partialDeriv (fun z => smoothFlux a W z p) p (normalPoint a y)=
      2*normalS a y.1*boxGrad a V p y := by
  let z := normalPoint a y
  let P := fun i x => densitized a V x i
  have r : expandPoint a z=coords y := normal_inverse m.1
  have c : Tendsto (vary z p) (𝓝 (z p)) (𝓝 z) := by
    simpa only [vary_self] using (vary_cont z p).tendsto (z p)
  have g := (tube_germ ha e m p).comp_tendsto c
  have u := line_deriv ((smoothFlux_diff ha d p).differentiable (by norm_num) z) p
  have o (i : Fin 4) : HasDerivAt (fun t => P i (vary (expandPoint a z) i t))
      (boxGrad a V i y) (expandPoint a z i) := by
    rw [r]
    exact line_deriv (densitized_diff ha (coords_chart m) v i) i
  rw [←u.deriv]
  change (fun t => smoothFlux a W (vary z p t) p)=ᶠ[𝓝 (z p)]
    (fun t => rowScale p (vary z p t 0)*P p (expandPoint a (vary z p t))) at g
  rw [g.deriv_eq]
  revert g
  clear u c
  refine Fin.cases ?_ (fun i => ?_) p
  · intro _
    have b : HasDerivAt (fun t => P 0 (vary (expandPoint a z) 0 t))
        (boxGrad a V 0 y) (normalR a (z 0)) := o 0
    have w := (b.comp (z 0) (normalR_derivative a (z 0))).deriv
    simp only [rowScale,if_true,one_mul,expand_radial]
    rw [mul_comm (2*normalS a y.1)]
    exact w
  · intro _
    have b : HasDerivAt (fun t => P i.succ (vary (expandPoint a z) i.succ t))
        (boxGrad a V i.succ y) (z i.succ) := by
      have f : expandPoint a z i.succ=z i.succ := by fin_cases i <;> rfl
      rw [←f]
      exact o _
    have eq (t) : rowScale i.succ (vary z i.succ t 0)=2*z 0 := by simp [rowScale,vary,Ne.symm (Fin.succ_ne_zero i)]
    simp only [eq,expand_angular]
    exact (b.const_mul (2*z 0)).deriv

end Ricci5.EguchiHanson.AngularForms.FrameJet
