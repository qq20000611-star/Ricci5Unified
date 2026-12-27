import Ricci5.KummerPolarPatch
import Ricci5.KummerWeakChartTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Removing the two affine axes and the omitted meridian of the cap. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


open Hopf Metric EHBolt

theorem axes_null : ∀ᵐ p ∂windowHaar, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
  have h : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by simp [ae_iff]
  have e (j : Fin 4) : ∀ᵐ x : Hopf.Source ∂volume, x j ≠ 0 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 4 => (volume : Measure ℝ)) j).ae h
  have ms : MeasurableSet {p : C2 | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
    (((isClosed_eq continuous_fst continuous_const).isOpen_compl).inter
      ((isClosed_eq continuous_snd continuous_const).isOpen_compl)).measurableSet
  rw [windowHaar, ae_map_iff windowLinear.continuous.measurable.aemeasurable ms]
  filter_upwards [e 0, e 2] with x h0 h2
  exact ⟨fun he => h0 (congrArg Complex.re he),fun he => h2 (congrArg Complex.re he)⟩

theorem patch_north (b : Tip) (P : BackgroundScale) :
    ∀ᵐ y ∂flatMeasure, y ∈ corePatch b P.S → y ∈ chartSet b false := by
  let i := ChartIndex.cap b true
  let : Nonempty i.domain := ⟨boltParameter 0⟩
  let s : Set C2 := affineDomain ∩ {x | x.1 = 0}
  have ms : MeasurableSet s := affineDomain_open.measurableSet.inter
    (isClosed_eq continuous_fst continuous_const).measurableSet
  have sub : s ⊆ i.chart.target := by rw [i.chart_target]; exact inter_subset_left
  have hn : windowHaar s = 0 :=
    by
      apply measure_mono_null _ (ae_iff.mp axes_null)
      intro x hx he
      exact he.1 hx.2
  have hn' : flatMeasure (i.chart.symm '' s) = 0 := by
    rw [flat_chart_measure i ms sub,hn,mul_zero]
  have e : ∀ᵐ y ∂flatMeasure, y ∉ i.chart.symm '' s := by simpa only [ae_iff,not_not,ofPred_mem_eq] using hn'
  filter_upwards [e] with y hy
  intro hh
  by_contra ne
  obtain ⟨p,hp,he⟩ := south_exception b P hh ne
  exact hy ⟨p.val,⟨p.property,hp⟩,(i.chart_symm_param p).trans he⟩

end Ricci5.Kummer.Forms.IndependentMarking
