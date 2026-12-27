import Ricci5.KummerOrbitExceptionalFamily

variable [flatShapeData : Ricci5.Kummer.FlatShape]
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


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}
variable {p : Labels} {s : Tip → Bool} {i : ChartIndex} [Nonempty i.domain]
    {o : C2} {r t : ℝ} {S : Set C2}

omit [Nonempty i.domain] in
theorem scaledExact_sub {w v : RealCovector} (hw : SmoothCovector w) (hv : SmoothCovector v)
    {x : C2} (hx : zoom o r t x ∈ i.domain) :
    scaledExact i o r t (w-v) x = scaledExact i o r t w x - scaledExact i o r t v x := by
  have e : exactTest (w-v) i (zoom o r t x) =
      exactTest w i (zoom o r t x) - exactTest v i (zoom o r t x) :=
    exactTest_sub_frame hw hv (i.atParam ⟨_,hx⟩)
  rw [scaledExact,scaledExact,scaledExact,e,map_sub]

theorem scaledExact_control (h : M.Realizes p s) (det : M.densityClose)
    (hr : 0 < r) (ht : 0 < t) (hk : IsCompact S) (dom : S ⊆ M.zoomDomain i o r t) :
    ∃ C : ℝ, 0 < C ∧ ∀ w, SmoothCovector w →
      (∫ x in S, ‖scaledExact i o r t w x‖^2 ∂windowHaar) ≤
      C * ∫ y, M.exactEnergy w y ∂flatMeasure := by
  let P := M.scaledRows i o r t
  have sm : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.mpr (M.scaledRows_smooth i o r t)
  have ct : Continuous (rowJet P) :=
    sm.continuous.prodMk (sm.fderiv_right (m:=∞) (by simp)).continuous
  have kn : ∀ z ∈ rowJet P '' S, negativeKernel z.1 := by
    rintro _ ⟨x,_,rfl⟩
    exact M.scaledRows_kernel i o hr ht x
  obtain ⟨G,gp,get⟩ := scaled_control (hk.image ct) kn
  let c := 2 * Complex.normSq i.areaCoefficient
  have cp : 0 < c := lt_of_le_of_ne (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    (area_nonzero i).symm
  refine ⟨(3*G)/(c*(r*t)^2),by positivity,fun w hw => ?_⟩
  let W : SmoothPotentialTriple := ⟨fun _ => w,fun _ => hw⟩
  have bd (x) (hx : x ∈ S) : ‖scaledExact i o r t w x‖^2 ≤
      3*G * M.exactEnergy w (i.chart.symm (zoom o r t x)) := by
    have e := get M h det i o hr ht x (dom hx) ⟨x,hx,rfl⟩ W
    have l := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (chartTriple i o r t W x) 0) 2
    apply l.trans
    apply e.trans
    simp [tripleEnergy,W]
    linarith
  have cf : ContinuousOn (scaledExact i o r t w) S := by
    intro x hx
    exact (scaledExact_regular hw (i.chart_target ▸ (dom hx).1)).1.continuousAt.continuousWithinAt
  have cmp := zoom_integral_le i o hr ht hk (fun x hx => (dom hx).1)
    (((M.exactEnergy_integral h hw).1).const_mul (3*G))
    (fun y => mul_nonneg (by positivity) (M.exactEnergy_nonneg h _ _))
    ((cf.norm.pow 2).integrableOn_compact hk) bd
  rw [integral_const_mul] at cmp
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold c
  simp only [Pi.pow_apply] at cmp
  linarith only [cmp]

end Ricci5.Kummer.Forms.IndependentMarking
