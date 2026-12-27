import Ricci5.KummerBackgroundModels
import Ricci5.KummerBackgroundMass

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform estimate and trivial kernel on the actual cutoff background.
No model convergence, separate metric hypotheses or a priori bound
on the unknown appears in these statements. -/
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

variable {ν α : ℝ} {u f : OneForm}

theorem weight_iff (P : BackgroundScale) (ν : ℝ) (w : OneForm) {M : ℝ} (hM : 0≤M) :
    atWeight (geometry P) ν w M ↔ FibreWeight.Bounded P (-ν) (M^2) w := by
  unfold atWeight SizeBound FibreWeight.Bounded
  apply forall_congr'
  intro y
  change size P ν P.energy w y ≤ M ↔ _
  rw [← size_squared]
  have nn : 0≤size P ν P.energy w y := size_nonneg (geometry P) ν w y
  exact (sq_le_sq₀ nn hM).symm

theorem uniform (ha : 0<α) (hb : α<1) (lo : 0<ν) (hi : ν<2) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ Q : BackgroundScale, SmallScale Q ε →
      ∀ (v w : OneForm) (F : ℝ), Equation Q v w → SmoothInCharts v → 0≤F →
      FibreWeight.Bounded Q (-(ν+2)) (F^2) w → SourceCharts Q ν α w F →
      FibreWeight.Bounded Q (-ν) ((C*F)^2) v := by
  obtain ⟨ε,C,he,hc,H⟩ := models.uniform ha hb lo hi
  refine ⟨ε,C,he,hc,?_⟩
  intro Q small v w F eq sm nn val patches
  apply (weight_iff Q ν v (mul_nonneg hc.le nn)).mp
  exact H _ (mem_range_self Q) small v w F
    ⟨eq.physical,sm,weight_finite Q ν sm.continuous,nn,(weight_iff Q (ν+2) w nn).mpr val,patches⟩

theorem no_kernel :
    ∃ ε : ℝ, 0<ε ∧ ∀ Q : BackgroundScale, SmallScale Q ε →
      ∀ v : OneForm, Equation Q v 0 → SmoothInCharts v → v=0 := by
  obtain ⟨ε,he,H⟩ := models.no_kernel (by norm_num : (0:ℝ)<1) (by norm_num)
  exact ⟨ε,he,fun Q small v eq sm => H _ (mem_range_self Q) small v eq.physical sm
    (weight_finite Q 1 sm.continuous)⟩

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
