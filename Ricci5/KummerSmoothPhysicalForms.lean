import Ricci5.KummerCoreArithmetic
import Ricci5.KummerPhysicalCubes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth sections in the original complex charts give the regularity
needed for the physical equations in every admissible cube. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness

def SmoothInCharts (u : OneForm) : Prop :=
  ∀ i : ChartIndex, ContDiffOn ℝ (⊤ : ℕ∞) (representative u i) i.domain

theorem SmoothInCharts.continuous {u : OneForm} (hu : SmoothInCharts u) : ContinuousInCharts u :=
  fun i => continuousOn_iff_continuous_restrict.mp (hu i).continuousOn

theorem SmoothInCharts.smul {u : OneForm} (hu : SmoothInCharts u) (c : ℝ) : SmoothInCharts (c • u) := by
  intro i
  simp only [show representative (c • u) i=(fun z => c • representative u i z) by funext z; exact representative_smul ..]
  exact (contDiffOn_const (c:=c)).smul (hu i)

theorem complex_coordinates_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => complexCoordinates x) := by
  have ev (i : I) : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => x i) := contDiff_apply ℝ ℝ i
  exact (Complex.equivRealProdCLM.symm.contDiff.comp ((ev 0).prodMk (ev 1))).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp ((ev 2).prodMk (ev 3)))

theorem cone_component_smooth (j : I) : ContDiff ℝ (⊤ : ℕ∞) (fun v : C2 => coneComponent v j) := by
  fin_cases j
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact (Complex.imCLM.contDiff.comp contDiff_fst).neg
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact (Complex.imCLM.contDiff.comp contDiff_snd).neg

theorem SmoothInCharts.lift {u : OneForm} (hu : SmoothInCharts u) (b : Tip) (s : Bool) {p : C2}
    (hl : lead s p≠0) (hflat : flatNorm p<coreRadius^2) : ContDiffAt ℝ (⊤ : ℕ∞) (inLift u b s) p := by
  have enc := encode_analytic s hl
  have rep : ContDiffAt ℝ (⊤ : ℕ∞) (representative u (.cap b s)) (encodeFlat s p) := by
    have dom : encodeFlat s p∈affineDomain := by change radiusSq _<_; rwa [(encode_pullbacks s hl).1]
    exact ((hu (.cap b s)) _ dom).contDiffAt (affineDomain_open.mem_nhds dom)
  have coeff := rep.comp p ((enc.restrict_scalars ℝ).of_le le_top)
  have vec (v : C2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => fderiv ℂ (encodeFlat s) q v) p :=
    (((enc.fderiv_right (m:=⊤) (by simp)).clm_apply (contDiffAt_const (c:=v))).restrict_scalars ℝ).of_le le_top
  have pair (v : C2) : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q => covPair (representative u (.cap b s) (encodeFlat s q)) (fderiv ℂ (encodeFlat s) q v)) p :=
    (coeff.fst.mul (vec v).fst).add (coeff.snd.mul (vec v).snd)
  exact (pair (1,0)).prodMk (pair (0,1))

theorem SmoothInCharts.window {u : OneForm} (hu : SmoothInCharts u) (t : Torus) (j : I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (windowReal t u j) (complexCoordinates ⁻¹' windowDomain t) :=
  (cone_component_smooth j).contDiffOn.comp ((hu (.window t)).comp complex_coordinates_smooth.contDiffOn
    (fun _ h => h)) (fun _ _ => Set.mem_univ _)

theorem SmoothInCharts.regular {u : OneForm} (hu : SmoothInCharts u) {P : BackgroundScale} {h : ℝ}
    {c : LocalPatch} (H : Admissible P h c) : c.regularOn P u h := by
  cases c with
  | core b s p =>
    refine ⟨affineDomain,affineDomain_open,?_,hu (.cap b s)⟩
    intro x hx
    change radiusSq (CapScale.dilate P.a _) < _
    rw [CapScale.dilate_radius]
    have small:=P.fit
    exact (H.2.2 x hx).trans_lt (by linarith [core_sq_pos,core_sq_le])
  | shell b s r z =>
    let O := {q : C2 | lead s q≠0 ∧ flatNorm q<coreRadius^2}
    have leadC : Continuous (lead s) := by cases s; exact continuous_fst; exact continuous_snd
    have op : IsOpen O := (isOpen_ne_fun leadC continuous_const).inter (isOpen_lt flatNorm_continuous continuous_const)
    refine ⟨O,op,?_,fun q hq => (hu.lift b s hq.1 hq.2).contDiffWithinAt⟩
    intro x hx
    obtain ⟨low,rad,_⟩ := H.2.2.2 x hx
    have nz := norm_pos_iff.mp (P.ha.trans_le low)
    refine ⟨?_,?_⟩
    · rw [show lead s (r • location z x)=r • lead s (location z x) by cases s <;> rfl]; exact smul_ne_zero (P.ha.trans_le H.1).ne' nz
    · rw [flatNorm_scale]; exact rad.trans_lt (by core_bound)
  | window t =>
    refine ⟨_,(windowDomain_open t).preimage complexCoordinates.continuous,?_,hu.window t⟩
    intro x hx
    obtain ⟨q,e,_⟩ := H x hx
    change complexCoordinates x∈windowDomain t
    exact e ▸ q.property

end Ricci5.Kummer.Concentration
