import Ricci5.KummerPhysicalProblem

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smoothness with respect to the centre, the radius and the argument
of the normalized covector. This also accounts for the moving cap frame. -/
noncomputable section
open Set Filter Topology Function Metric
open scoped ENNReal
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness
namespace Physical

private theorem normalized_component (j : I) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w : C2 => ComplexChart.realForm (fun _ => w) j 0) := by
  have a : ContDiff ℝ (⊤ : ℕ∞) (fun w : C2 => w.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have b : ContDiff ℝ (⊤ : ℕ∞) (fun w : C2 => w.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  fin_cases j
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact (Complex.imCLM.contDiff.comp contDiff_fst).neg
  · exact a.add a
  · exact (b.add b).neg

open CenteredCap in
theorem moving_dual_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : C2 × C2 => (adapted z.1).dual z.2) := by
  have g : ContDiff ℝ (⊤ : ℕ∞) (fun p : C2 => (gain p:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp gain_smooth
  have hg := g.comp (contDiff_fst (F:=C2))
  have hi := (g.inv (fun p => by exact_mod_cast (gain_pos p).ne')).comp (contDiff_fst (F:=C2))
  have ht := tilt_smooth.comp (contDiff_fst (F:=C2))
  have u := (contDiff_fst (𝕜:=ℝ) (E:=ℂ) (F:=ℂ) (n:=(⊤ : ℕ∞))).comp (contDiff_snd (E:=C2))
  have v := (contDiff_snd (𝕜:=ℝ) (E:=ℂ) (F:=ℂ) (n:=(⊤ : ℕ∞))).comp (contDiff_snd (E:=C2))
  exact ((hg.mul u).add ((ht.mul hg).mul v)).prodMk (hi.mul v)

set_option maxHeartbeats 600000 in
theorem core_values_smooth (P : BackgroundScale) (δ : ℝ) {u : OneForm} (hu : SmoothInCharts u)
    (b : Tip) (s : Bool) (k : I) {z : C2 × E}
    (dom : CapHodgeScale.linear P.a (CenteredCap.location z.1 z.2)∈affineDomain) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v : C2 × E => (LocalPatch.core b s v.1).values P δ u k v.2) z := by
  let loc (v : C2 × E) := CapHodgeScale.linear P.a (CenteredCap.location v.1 v.2)
  have hl : ContDiff ℝ (⊤ : ℕ∞) loc := (CapHodgeScale.linear P.a).contDiff.comp CenteredCap.location_smooth
  have rep := ((hu (.cap b s)) (loc z) dom).contDiffAt (affineDomain_open.mem_nhds dom)
  have field := (contDiffAt_const (c:=multiplier P.a δ)).smul
    ((CapHodgeScale.linear P.a).contDiff.contDiffAt.comp z (rep.comp z hl.contDiffAt))
  have whole := (normalized_component k).contDiffAt.comp z
    (moving_dual_smooth.contDiffAt.comp z (contDiffAt_fst.prodMk field))
  exact whole

theorem shell_values_smooth (P : BackgroundScale) (δ : ℝ) {u : OneForm} (hu : SmoothInCharts u)
    (b : Tip) (s : Bool) (k : I) {z : ShellParameters × E}
    (hr : 0<z.1.1) (hl : lead s (shellPoint z)≠0) (rad : flatNorm (shellPoint z)<coreRadius^2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ShellParameters × E => (LocalPatch.shell b s v.1.1 v.1.2).values P δ u k v.2) z := by
  have loc := shell_point_smooth.contDiffAt (x:=z)
  have r : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ShellParameters × E => v.1.1) z := contDiffAt_fst.comp z contDiffAt_fst
  have mult : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : ShellParameters × E => multiplier v.1.1 δ) z :=
    (r.mul ((r.pow 4).rpow_const_of_ne (by dsimp; positivity))).inv (by dsimp; positivity)
  have field := mult.smul (r.smul ((hu.lift b s hl rad).comp z loc))
  have whole := (normalized_component k).contDiffAt.comp z
    ((squeeze.dual.restrictScalars ℝ).contDiff.contDiffAt.comp z field)
  exact whole

end Physical
end Ricci5.Kummer.Concentration
