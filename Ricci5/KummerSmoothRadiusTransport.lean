import Ricci5.KummerCapSurfaceFrame
import Mathlib.Geometry.Manifold.Algebra.LieGroup

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth dependence of the actual disk transport on the two radii
and on the point of the resolved K3, including the bolt and the face. -/
noncomputable section
open Set Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.MovingDisk
open CanonicalForm CapMetric RealGeometry CapFrame

private theorem dilation_smooth : ContDiff ℝ (⊤:ℕ∞) (fun p : ℝ × C2 => multiplyFibre p.1 p.2) :=
  (contDiff_fst.comp contDiff_snd).prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (contDiff_snd.comp contDiff_snd))

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

theorem scale_smooth (b : Tip) {A B : X → Cut} {u : X → Resolved}
    (hA : ContMDiff I 𝓘(ℝ,ℝ) (⊤:ℕ∞) (fun x => (A x).val))
    (hB : ContMDiff I 𝓘(ℝ,ℝ) (⊤:ℕ∞) (fun x => (B x).val))
    (hu : ContMDiff I realModel (⊤:ℕ∞) u) (hm : ∀ x,u x∈disk b (A x)) :
    ContMDiff I realModel (⊤:ℕ∞) (fun x => (scale b (A x) (B x) ⟨u x,hm x⟩).val) := by
  let out (x : X) := (scale b (A x) (B x) ⟨u x,hm x⟩).val
  have sc : Continuous out := scale_continuous b (hA.continuous.subtype_mk _) (hB.continuous.subtype_mk _)
    hu.continuous hm
  intro x
  obtain ⟨s,hs⟩ := (hm x).1
  have ht := scale_mem b (A x) (B x) ⟨u x,hm x⟩ s hs
  let F := chartFrameAt b s hs
  let G := chartFrameAt b s ht
  let i := ChartIndex.cap b s
  letI : Nonempty i.domain := ⟨F.parameter⟩
  have inputNear : ∀ᶠ y in 𝓝 x, u y∈F.chart.source :=
    (hu x).continuousAt.preimage_mem_nhds (F.chart.open_source.mem_nhds F.in_source)
  have outputNear : ∀ᶠ y in 𝓝 x, out y∈G.chart.source :=
    sc.continuousAt.preimage_mem_nhds (G.chart.open_source.mem_nhds G.in_source)
  let coord (y : X) := multiplyFibre ((B y).val/(A y).val) (F.chart (u y))
  have e : ∀ᶠ y in 𝓝 x, out y=G.chart.symm (coord y) := by
    filter_upwards [inputNear,outputNear] with y hy hq
    have a := ChartIndex.cap_at_source b s (y:=u y) hy
    have d := ChartIndex.cap_at_source b s (y:=out y) hq
    have eqn := scale_coordinates b (A y) (B y) ⟨u y,hm y⟩ s a.1
    have val : G.chart (out y)=coord y := d.2.trans (eqn.trans (congrArg (multiplyFibre _) a.2.symm))
    rw [←val,G.chart.left_inv hq]
  have inside : coord x∈G.chart.target := by
    have d := ChartIndex.cap_at_source b s (y:=out x) G.in_source
    have a := ChartIndex.cap_at_source b s (y:=u x) F.in_source
    have e₀ := scale_coordinates b (A x) (B x) ⟨u x,hm x⟩ s a.1
    have val : G.chart (out x)=coord x := d.2.trans (e₀.trans (congrArg (multiplyFibre _) a.2.symm))
    rw [←val]; exact G.chart.map_source G.in_source
  have ratio : ContDiffAt ℝ (⊤:ℕ∞) (fun r : ℝ × ℝ => r.1/r.2) ((B x).val,(A x).val) :=
    contDiffAt_fst.div contDiffAt_snd (A x).property.1.ne'
  have den := ratio.contMDiffAt.comp x ((hB x).prodMk_space (hA x))
  have par := ((realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)).comp x (hu x)
  have coords : ContMDiffAt I complexCoordinatesModel (⊤:ℕ∞) coord x :=
    dilation_smooth.contMDiff.contMDiffAt.comp x (den.prodMk_space par)
  exact (((realChart_symm_smooth G).contMDiffAt (G.chart.open_target.mem_nhds inside)).comp x coords).congr_of_eventuallyEq e

end Ricci5.Kummer.MovingDisk
