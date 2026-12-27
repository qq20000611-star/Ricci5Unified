import Ricci5.KummerSchauderPatch

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On each fixed patch, convergence against individual tangent vectors
suffices for convergence of every rescaled component. Neither smoothness
of the limit nor a uniform convergence hypothesis is needed. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Ricci5.LocalMetric.ShiftedSlice
namespace Physical.CutMetric.SchauderPatch

variable {l : Filter ℕ} {u : ℕ → OneForm} {v : OneForm}

private theorem representative_tendsto
    (h : ∀ (y : Resolved) (w : SurfaceTangent y), Tendsto (fun n => u n y w) l (𝓝 (v y w)))
    (i : ChartIndex) (z : C2) :
    Tendsto (fun n => representative (u n) i z) l (𝓝 (representative v i z)) := by
  by_cases hz : z ∈ i.domain
  · let p : i.domain := ⟨z,hz⟩
    let F := i.atParam p
    simp only [representative,dite_eq_left hz]
    exact (h (i.param p) (F.components.symm (1,0))).prodMk_nhds
      (h (i.param p) (F.components.symm (0,1)))
  · simp only [representative,dite_eq_right hz]
    exact tendsto_const_nhds

private theorem lift_tendsto
    (h : ∀ (y : Resolved) (w : SurfaceTangent y), Tendsto (fun n => u n y w) l (𝓝 (v y w)))
    (b : Tip) (i : Bool) (p : C2) :
    Tendsto (fun n => inLift (u n) b i p) l (𝓝 (inLift v b i p)) := by
  let D := fderiv ℂ (encodeFlat i) p
  let L := fun z : C2 => FibreWeight.coefficients ((covMap z).comp D)
  have c : Continuous L := by
    simp only [L,FibreWeight.coefficients,ContinuousLinearMap.comp_apply,covMap_apply,covPair]
    fun_prop
  exact (c.tendsto _).comp (representative_tendsto h (.cap b i) (encodeFlat i p))

theorem read_tendsto (A : SchauderPatch) (P : BackgroundScale) (ν : ℝ)
    (h : ∀ (y : Resolved) (w : SurfaceTangent y), Tendsto (fun n => u n y w) l (𝓝 (v y w)))
    (x : R) : Tendsto (fun n => A.read P ν (u n) x) l (𝓝 (A.read P ν v x)) := by
  cases A with
  | flat =>
    exact (coeff_cont.tendsto _).comp (representative_tendsto h (.window (wrap x)) 0)
  | cap b i z =>
    let L := CapHodgeScale.linear P.a
    have c := (L.continuous.tendsto _).comp
      (representative_tendsto h (.cap b i) (L (coord.symm x)))
    exact (coeff_cont.tendsto _).comp (c.const_smul (multiplier P.a (-ν)))
  | cone b i r z =>
    let p := coord.symm (Dilation.coord 0 r x)
    have c := (coeff_cont.tendsto _).comp (lift_tendsto h b (side p) p)
    exact c.const_smul (r^ν)

end Physical.CutMetric.SchauderPatch
end Ricci5.Kummer.Concentration

