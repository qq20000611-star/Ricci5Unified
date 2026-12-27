import Ricci5.KummerHolderInverse
import Ricci5.KummerWholeSequence
import Ricci5.KummerWholeC2

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The classical solution can be recovered from any bounded smoothing
by taking a full sequence. The convergence holds for two derivatives on
every strictly smaller coordinate ball, without a countability restriction
on the set of centers. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open FlatHodge hiding OneForm

open Schauder.SecondOrder Localize
variable {P : BackgroundScale} {ν α δ C D F : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}
    {f v : OneForm}

def ConvergesInCharts (P : BackgroundScale) (patch : Resolved → SchauderPatch)
    (ν δ : ℝ) (u : ℕ → OneForm) (v : OneForm) : Prop :=
  ∀ y r, r < δ →
    let z := (patch y).read P ν v
    let a := fun n => (patch y).read P ν (u n)
    let K := closedBall (patch y).center r
    TendstoUniformlyOn a z atTop K ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (a n)) (fderiv ℝ z) atTop K ∧
    TendstoUniformlyOn (fun n => fderiv ℝ (fderiv ℝ (a n))) (fderiv ℝ (fderiv ℝ z)) atTop K

theorem SchauderInverse.tendsto_charts (G : SchauderInverse P lo ha hb δ C D)
    (hd : 0 < δ) (hc : 0 < C) (hD : 0 < D) {g : ℕ → Covector P}
    (b : ∀ n, sourceSize P lo ha hb (read_smooth (g n)) ≤ F)
    (lim : ∀ (y : Resolved) (w : SurfaceTangent y),
      Tendsto (fun n => readForm (g n) y w) atTop (𝓝 (f y w)))
    (hv : ChartSolution P G.patch ν δ v f) :
    ConvergesInCharts P G.patch ν δ (fun n => readForm (G.solve (g n))) v := by
  have pt := G.tendsto_solution hd hc hD b lim hv
  intro y r hr
  let A := G.patch y
  let U := fun n => A.read P ν (readForm (G.solve (g n)))
  have bounds (n : ℕ) : OnBall (U n) A.center δ α (D*F) :=
    OnBall.mono (G.second y (g n)) (Subset.refl _)
      (mul_le_mul_of_nonneg_left (b n) hD.le)
  exact OnBall.tendsto_c2 (v:=A.read P ν v) ha bounds
    (fun x _ => A.read_tendsto P ν pt x) hr

theorem cut_holder_approximation (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ C D : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
    ∀ P : BackgroundScale, SmallScale P ε →
    ∃ G : SchauderInverse P lo ha hb δ C D, ∀ f : OneForm, LocallyHolder f α →
    ∃ u : OneForm, ChartSolution P G.patch ν δ u f ∧
      (∀ v, ChartSolution P G.patch ν δ v f → v = u) ∧
      (∃ F, BoundedApproximation P lo ha hb F f) ∧
      ∀ (g : ℕ → Covector P) (F : ℝ),
        (∀ n, sourceSize P lo ha hb (read_smooth (g n)) ≤ F) →
        (∀ (y : Resolved) (w : SurfaceTangent y),
          Tendsto (fun n => readForm (g n) y w) atTop (𝓝 (f y w))) →
        ConvergesInCharts P G.patch ν δ (fun n => readForm (G.solve (g n))) u := by
  obtain ⟨ε,d,c,k,he,hd,h1,hc,hk,H⟩ := cut_holder_inverse lo hi ha hb
  refine ⟨ε,d,c,k,he,hd,h1,hc,hk,?_⟩
  intro Q small
  obtain ⟨L,hL⟩ := H Q small
  refine ⟨L.toSchauderInverse,?_⟩
  intro w hw
  obtain ⟨u,hu,unique⟩ := (hL w hw).1
  exact ⟨u,hu,unique,hw.bounded Q lo ha hb,
    fun _ _ b lim => L.toSchauderInverse.tendsto_charts hd hc hk b lim hu⟩

end Ricci5.Kummer.RealGeometry
