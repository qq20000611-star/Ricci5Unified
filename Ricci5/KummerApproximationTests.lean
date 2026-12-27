import Ricci5.KummerSchauderApproximation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. Uniform upper bounds on smooth data pass to the actual limit
section, including the two-point tests in each admissible cube. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness
namespace Concentration.Physical

private theorem component_cont (j : I) :
    Continuous (fun w : C2 => ComplexChart.realForm (fun _ => w) j 0) := by
  have a : Continuous (fun w : C2 => w.2.re) := Complex.continuous_re.comp continuous_snd
  have b : Continuous (fun w : C2 => w.2.im) := Complex.continuous_im.comp continuous_snd
  fin_cases j
  · exact Complex.continuous_re.comp continuous_fst
  · exact (Complex.continuous_im.comp continuous_fst).neg
  · exact a.add a
  · exact (b.add b).neg

variable {ι : Type*} {l : Filter ι} {U : ι → OneForm} {f : OneForm}
  {P : BackgroundScale} {ν α F : ℝ}

theorem sourceValues_tendsto (P : BackgroundScale) (ν : ℝ)
    (h : ∀ (y : Resolved) (w : SurfaceTangent y),
      Tendsto (fun n => U n y w) l (𝓝 (f y w))) (c : LocalPatch) (j : I) (x : E) :
    Tendsto (fun n => sourceValues P ν (U n) c j x) l (𝓝 (sourceValues P ν f c j x)) := by
  have rep (i : ChartIndex) (z : C2) :
      Tendsto (fun n => representative (U n) i z) l (𝓝 (representative f i z)) := by
    by_cases hz : z ∈ i.domain
    · let p : i.domain := ⟨z,hz⟩
      let F := i.atParam p
      simp only [representative,dite_eq_left hz]
      exact (h (i.param p) (F.components.symm (1,0))).prodMk_nhds
        (h (i.param p) (F.components.symm (0,1)))
    · simp only [representative,dite_eq_right hz]
      exact tendsto_const_nhds
  cases c with
  | core b s p =>
    let L := CapHodgeScale.linear P.a
    have H := ((L.continuous.tendsto _).comp
      (rep (.cap b s) (L (CenteredCap.location p x)))).const_smul (multiplier P.a (-(ν+2)))
    exact ((component_cont j).tendsto _).comp
      (((CenteredCap.adapted p).dual.continuous.tendsto _).comp H)
  | shell b s r z =>
    let p := r • location z x
    let D := fderiv ℂ (encodeFlat s) p
    let L := fun v : C2 => FibreWeight.coefficients ((covMap v).comp D)
    have hc : Continuous L := by
      simp only [L,FibreWeight.coefficients,ContinuousLinearMap.comp_apply,covMap_apply,covPair]
      fun_prop
    have H := (hc.tendsto _).comp (rep (.cap b s) (encodeFlat s p))
    exact ((component_cont j).tendsto _).comp
      ((squeeze.dual.continuous.tendsto _).comp
        ((H.const_smul r).const_smul (multiplier r (-(ν+2)))))
  | window t =>
    exact ((cone_component_smooth j).continuous.tendsto _).comp
      (rep (.window t) (complexCoordinates x))

theorem SourceCharts.of_tendsto [l.NeBot]
    (h : ∀ (y : Resolved) (w : SurfaceTangent y),
      Tendsto (fun n => U n y w) l (𝓝 (f y w)))
    (b : ∀ᶠ n in l, SourceCharts P ν α (U n) F) : SourceCharts P ν α f F := by
  intro c r hr h1 ok j
  have conv := sourceValues_tendsto P ν h c j
  constructor
  · intro x hx
    exact le_of_tendsto (conv x).abs (b.mono fun _ hn => (hn c r hr h1 ok j).1 x hx)
  · intro x hx y hy
    exact le_of_tendsto ((conv x).sub (conv y)).abs
      (b.mono fun _ hn => (hn c r hr h1 ok j).2 x hx y hy)

end Concentration.Physical

namespace RealGeometry
open Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem BoundedApproximation.tests {P : BackgroundScale} {ν α F : ℝ}
    {lo : 0 < ν} {ha : 0 < α} {hb : α < 1} {f : OneForm}
    (h : BoundedApproximation P lo ha hb F f) :
    0 ≤ F ∧ atWeight (geometry P) (ν+2) f F ∧ SourceCharts P ν α f F := by
  obtain ⟨g,b,lim⟩ := h
  have B (n : ℕ) := (sourceSize_iff lo ha hb (read_smooth (g n))).mp (b n)
  have val (n : ℕ) := (weight_iff P (ν+2) _ (B n).1).mpr (B n).2.1
  obtain ⟨l,hl,v,le,conv,hv⟩ := form_cluster val
  have eq : v = f := by
    funext y
    apply ContinuousLinearMap.ext
    intro w
    exact tendsto_nhds_unique (conv y w) ((lim y w).mono_left le)
  exact ⟨(B 0).1,eq ▸ hv,SourceCharts.of_tendsto lim (.of_forall fun n => (B n).2.2)⟩

end RealGeometry
end Ricci5.Kummer
