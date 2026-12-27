import Ricci5.KummerHolderFamily
import Ricci5.KummerMovingValues

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform Hölder estimates for the normalized values of local Hölder families
as both the centre of the chart and the evaluation point vary. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness
open RealGeometry.Localize
namespace Physical

private theorem component_c1 (j : I) :
    ContDiff ℝ 1 (fun w : C2 => ComplexChart.realForm (fun _ => w) j 0) := by
  have a : ContDiff ℝ 1 (fun w : C2 => w.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have b : ContDiff ℝ 1 (fun w : C2 => w.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  fin_cases j
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact (Complex.imCLM.contDiff.comp contDiff_fst).neg
  · exact a.add a
  · exact (b.add b).neg

set_option maxHeartbeats 600000 in
theorem family_core_values_holder (P : BackgroundScale) (δ : ℝ) {α : ℝ}
    (D : HolderFamily α) (ha : 0 ≤ α) (hb : α ≤ 1)
    (b : Tip) (s : Bool) (k : I) {z : C2 × E}
    (dom : CapHodgeScale.linear P.a (CenteredCap.location z.1 z.2) ∈ affineDomain) :
    UniformHolderNear α
      (fun n (v : C2 × E) => (LocalPatch.core b s v.1).values P δ (D.form n) k v.2) z := by
  let loc (v : C2 × E) := CapHodgeScale.linear P.a (CenteredCap.location v.1 v.2)
  have hl : ContDiff ℝ 1 loc :=
    (CapHodgeScale.linear P.a).contDiff.comp (CenteredCap.location_smooth.of_le (by simp))
  have rep := (D.holder_chart ha hb (.cap b s) (loc z) dom).precomp ha
    (hl.contDiffAt (x:=z))
  have field := rep.postcomp ((contDiff_const (c:=multiplier P.a δ)).smul
    (CapHodgeScale.linear P.a).contDiff)
  have centre := UniformHolderNear.of_c1 ha hb (contDiffAt_fst (𝕜:=ℝ) (p:=z))
  exact ((centre.prod field).postcomp (moving_dual_smooth.of_le (by simp))).postcomp
    (component_c1 k)

private theorem lift_holder {α : ℝ} (D : HolderFamily α)
    (ha : 0 ≤ α) (hb : α ≤ 1) (b : Tip) (s : Bool) {p : C2}
    (hl : lead s p ≠ 0) (rad : flatNorm p < coreRadius^2) :
    UniformHolderNear α (fun n => inLift (D.form n) b s) p := by
  have enc := encode_analytic s hl
  have dom : encodeFlat s p ∈ affineDomain := by
    change radiusSq _ < _
    rwa [(encode_pullbacks s hl).1]
  have rep := (D.holder_chart ha hb (.cap b s) (encodeFlat s p) dom).precomp ha
    ((enc.restrict_scalars ℝ).of_le (by simp))
  have pair_c1 : ContDiff ℝ 1 (fun z : C2 × C2 => covPair z.1 z.2) :=
    (contDiff_fst.fst.mul contDiff_snd.fst).add (contDiff_fst.snd.mul contDiff_snd.snd)
  have pair (v : C2) : UniformHolderNear α
      (fun n q => covPair (representative (D.form n) (.cap b s) (encodeFlat s q))
        (fderiv ℂ (encodeFlat s) q v)) p := by
    have vec : ContDiffAt ℝ 1 (fun q => fderiv ℂ (encodeFlat s) q v) p :=
      (((enc.fderiv_right (m:=⊤) (by simp)).clm_apply (contDiffAt_const (c:=v))).restrict_scalars ℝ).of_le
        (by simp)
    exact (rep.prod (UniformHolderNear.of_c1 ha hb vec)).postcomp pair_c1
  exact (pair (1,0)).prod (pair (0,1))

set_option maxHeartbeats 600000 in
theorem family_shell_values_holder (P : BackgroundScale) (δ : ℝ) {α : ℝ}
    (D : HolderFamily α) (ha : 0 ≤ α) (hb : α ≤ 1)
    (b : Tip) (s : Bool) (k : I) {z : ShellParameters × E}
    (hr : 0 < z.1.1) (hl : lead s (shellPoint z) ≠ 0)
    (rad : flatNorm (shellPoint z) < coreRadius^2) :
    UniformHolderNear α (fun n (v : ShellParameters × E) =>
      (LocalPatch.shell b s v.1.1 v.1.2).values P δ (D.form n) k v.2) z := by
  have loc : ContDiffAt ℝ 1 shellPoint z := shell_point_smooth.contDiffAt.of_le (by simp)
  have r : ContDiffAt ℝ 1 (fun v : ShellParameters × E => v.1.1) z :=
    contDiffAt_fst.comp z contDiffAt_fst
  have mult : ContDiffAt ℝ 1 (fun v : ShellParameters × E => multiplier v.1.1 δ) z :=
    (r.mul ((r.pow 4).rpow_const_of_ne (by dsimp; positivity))).inv (by dsimp; positivity)
  have sm : ContDiff ℝ 1 (fun a : ℝ × C2 => a.1 • a.2) := contDiff_fst.smul contDiff_snd
  have rep := (lift_holder D ha hb b s hl rad).precomp ha loc
  have field := ((UniformHolderNear.of_c1 ha hb r).prod rep).postcomp sm
  have scaled := ((UniformHolderNear.of_c1 ha hb mult).prod field).postcomp sm
  exact (scaled.postcomp (squeeze.dual.restrictScalars ℝ).contDiff).postcomp (component_c1 k)

theorem core_values_holder (P : BackgroundScale) (δ : ℝ) {u : OneForm} {α : ℝ}
    (D : Smoothing u α) (ha : 0 ≤ α) (hb : α ≤ 1)
    (b : Tip) (s : Bool) (k : I) {z : C2 × E}
    (dom : CapHodgeScale.linear P.a (CenteredCap.location z.1 z.2) ∈ affineDomain) :
    UniformHolderNear α
      (fun n (v : C2 × E) => (LocalPatch.core b s v.1).values P δ (D.form n) k v.2) z :=
  family_core_values_holder P δ D.family ha hb b s k dom

theorem shell_values_holder (P : BackgroundScale) (δ : ℝ) {u : OneForm} {α : ℝ}
    (D : Smoothing u α) (ha : 0 ≤ α) (hb : α ≤ 1)
    (b : Tip) (s : Bool) (k : I) {z : ShellParameters × E}
    (hr : 0 < z.1.1) (hl : lead s (shellPoint z) ≠ 0)
    (rad : flatNorm (shellPoint z) < coreRadius^2) :
    UniformHolderNear α (fun n (v : ShellParameters × E) =>
      (LocalPatch.shell b s v.1.1 v.1.2).values P δ (D.form n) k v.2) z :=
  family_shell_values_holder P δ D.family ha hb b s k hr hl rad

end Physical
end Ricci5.Kummer.Concentration

