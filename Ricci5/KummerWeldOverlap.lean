import Ricci5.KummerWeldAgree

/-! # Compatibility of the actual laws on product-chart overlaps -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Weld

open Kummer Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open BaseMetric (placed tangent height lateral Good)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
open Pencil (Stroke Input Positive)

open Canvas (Room frame decode encode sample point sectionAt plate output)
open AxialFamily (patch fits)
variable [FlatShape] {A : Site} {t o T α s r : ℝ} {u w : Stroke} {b : Spin} {H K : Pencil.Sheet C2}
    {p q : Room} {x y : C2} {M N : Form Room} {h : Fibre} {D : E →L[ℝ] E}
    {V W : J → Field} {z : Y} {a : E} {j : J}

open Kummer.Main
open Nonlinear (Solution)
open Outside (duration duration_pos)
open Panel (Stage)
variable {L : Kummer.Main.Setup} {l : ℝ} {P : FiveManifold} {i : Ix}

open Epoch (stop region line perturb law chart)
open Balance (co components traceConn)
open Channel (Law)
variable {B : Site} {v : Room} {C : Change Room} {D₀ D₁ : Law} {y₀ : Y}

variable (s₀ : Solution L l)

theorem overlap (r : t ∈ Ioo 0 (stop L)) (m : Good patch A P) (n : Good patch B P) :
    Channel.Morph (stop L) L.p.α (law s₀ A) (law s₀ B) (coords (A.convert B)) (t,A.chart P) := by
  let z := (t,A.chart P)
  have x : z ∈ region L A := ⟨r,BaseMetric.domain_mem m⟩
  have k := Epoch.interior L A
  have d : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (A.convert B) y.2 := by
    have p := A.chart.map_source m.1
    have q : A.chart.symm (A.chart P) ∈ B.chart.source := by rw [A.chart.left_inv m.1]; exact n.1
    filter_upwards [continuousAt_snd.eventually (A.chart.open_target.eventually_mem p),
      continuousAt_snd.eventually ((A.chart.continuousAt_symm p).eventually
        (B.chart.open_source.eventually_mem q))] with y h e using Site.smooth h e
  obtain ⟨D,u,o,f⟩ := mem_nhds_iff.mp ((k.openSet.eventually_mem x).and d)
  have l : Bootstrap.Interior (stop L) L.p.α D :=
    ⟨o,fun _ v => k.slabSet (u v).1,k.positive,fun _ v => k.after _ (u v).1,k.frac⟩
  have g (i : Ix) : Bootstrap.high (stop L) L.p.α D (coords (A.convert B) i) :=
    fun _ v => high k.frac k.positive (u v).2 i
  have y := reads s₀ (z:=(t,B.chart P)) (A:=B) ⟨r,BaseMetric.domain_mem n⟩
  have w : HeatChange.moveTo (coords (A.convert B)) z = (t,B.chart P) := by
    rw [move]; exact Site.step_map m.1 n.1 t
  have v : (state s₀ B (t,B.chart P)).Reads (law s₀ B)
      (HeatChange.moveTo (coords (A.convert B)) z) := by rw [w]; exact y
  have b := Canvas.plates fits m n (Epoch.band s₀ x)
  exact morph (matching (Canvas.charts m.1 n.1) (b.regular 1) (k.slabSet x) (fun i => g i z f))
    (agree s₀ r m n) (reads s₀ x) v l f g

end Ricci5.Weld
