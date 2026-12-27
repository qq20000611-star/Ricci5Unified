import Ricci5.KummerFiniteSource
import Ricci5.KummerBackgroundEstimate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single source size for every fixed smooth right-hand side.
It is the least admissible bound for the weighted pointwise tests
and the physical cube tests, including differences at every radius. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open MetricBounds
namespace CutMetric
open HodgeAffine
variable {P : BackgroundScale} {b : Tip} {i : Bool}

variable {ν α F : ℝ} {u f : OneForm}

/-- The actual weighted size of a smooth source. -/
def sourceSize (P : BackgroundScale) (lo : 0<ν) (ha : 0<α) (hb : α<1)
    (hf : SmoothInCharts f) :=
  max (supSize (geometry P) (ν+2) f) ‖forcingData (source_finite P lo ha hb hf)‖

theorem sourceSize_nonneg (P : BackgroundScale) (lo : 0<ν) (ha : 0<α) (hb : α<1)
    (hf : SmoothInCharts f) : 0 ≤ sourceSize P lo ha hb hf :=
  (norm_nonneg _).trans (le_max_right _ _)

theorem sourceSize_iff (lo : 0<ν) (ha : 0<α) (hb : α<1) (hf : SmoothInCharts f) :
    sourceSize P lo ha hb hf ≤ F ↔ 0≤F ∧
      FibreWeight.Bounded P (-(ν+2)) (F^2) f ∧ SourceCharts P ν α f F := by
  let finite := source_finite P lo ha hb hf
  constructor
  · intro h
    have nn := (sourceSize_nonneg P lo ha hb hf).trans h
    obtain ⟨hv,hc⟩ := max_le_iff.mp h
    exact ⟨nn,(weight_iff P (ν+2) f nn).mp (fun y =>
      (sup_bound (weight_finite P (ν+2) hf.continuous) y).trans hv),
      ForcingBound.mono (forcingData_bound finite) hc⟩
  · rintro ⟨nn,hv,hc⟩
    refine max_le ?_ (lp.norm_le_of_forall_le nn (f:=forcingData finite) ?_)
    · obtain ⟨y,_⟩ := mass_maximum P 0 hf.continuous
      exact csSup_le ⟨_,mem_range_self y⟩
        (forall_mem_range.mpr ((weight_iff P (ν+2) f nn).mpr hv))
    · exact (forcingBound_iff_samples nn).mp hc

theorem uniform_smooth (lo : 0<ν) (hi : ν<2) (ha : 0<α) (hb : α<1) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ Q : BackgroundScale, SmallScale Q ε →
      ∀ {v w : OneForm}, Equation Q v w → SmoothInCharts v → ∀ hw : SmoothInCharts w,
      supSize (geometry Q) ν v ≤ C * sourceSize Q lo ha hb hw := by
  obtain ⟨ε,C,he,hc,H⟩ := uniform ha hb lo hi
  refine ⟨ε,C,he,hc,?_⟩
  intro Q small v w eq sv sw
  obtain ⟨nn,hv,hh⟩ := (sourceSize_iff (P:=Q) lo ha hb sw).mp le_rfl
  obtain ⟨y,_⟩ := mass_maximum Q 0 sv.continuous
  exact csSup_le ⟨_,mem_range_self y⟩ (forall_mem_range.mpr
    ((weight_iff Q ν v (mul_nonneg hc.le nn)).mpr (H Q small v w _ eq sv nn hv hh)))

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
