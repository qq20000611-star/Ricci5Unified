import Ricci5.KummerOrbitFlatFirst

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

theorem mixed_regular (l : List C2) {B : C2 → Two} (h : ContDiff ℝ ∞ B)
    (c : HasCompactSupport B) :
    ContDiff ℝ ∞ (mixedTwo l B) ∧ HasCompactSupport (mixedTwo l B) := by
  induction l generalizing B with
  | nil => exact ⟨h,c⟩
  | cons v l ih =>
    have sm : ContDiff ℝ ∞ (directionalTwo v B) :=
      (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    exact ih sm (c.fderiv_apply ℝ v)

theorem mixed_append (l m : List C2) (B : C2 → Two) :
    mixedTwo (l ++ m) B = mixedTwo m (mixedTwo l B) := by
  induction l generalizing B with
  | nil => rfl
  | cons v l ih => exact ih _

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem slice_compact (L : E →L[ℝ] C2) (hi : Injective L) (x : C2) {B : C2 → Two}
    (c : HasCompactSupport B) : HasCompactSupport (fun u => B (x + L u)) := by
  have cl : IsClosedEmbedding (fun u => x + L u) :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (f:=L.toLinearMap) (LinearMap.ker_eq_bot.mpr hi))
  exact HasCompactSupport.intro (cl.isCompact_preimage c) fun _ hz =>
    image_eq_zero_of_notMem_tsupport hz

def SliceBound [MeasureSpace E] (L : E →L[ℝ] C2) (l : List C2) : Prop :=
  ∀ B : C2 → Two, ContDiff ℝ ∞ B → HasCompactSupport B → ∀ x,
    ‖B x‖ ≤ ∫ u : E, ‖mixedTwo l B (x + L u)‖

theorem slice_line (v : C2) (hv : v ≠ 0) :
    SliceBound (ContinuousLinearMap.toSpanSingleton ℝ v) [v] := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have hi : Injective L := by
    intro a b e
    exact smul_left_injective ℝ hv e
  intro B sm c x
  let f := fun u : ℝ => B (x + L u)
  have hf : ContDiff ℝ 1 f := (sm.of_le (by simp)).comp (contDiff_const.add L.contDiff)
  have cf : HasCompactSupport f := slice_compact L hi x c
  have e (u : ℝ) : deriv f u = mixedTwo [v] B (x + L u) := by
    have t : HasDerivAt (fun t => x + L t) v u := by
      simpa [L] using (hasDerivAt_id' u).smul_const v |>.const_add x
    exact ((sm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u t).deriv
  have i : Integrable (deriv f) volume := (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport cf.deriv
  have a := (norm_integral_le_integral_norm (deriv f) (μ:=volume.restrict (Iic 0))).trans
    (setIntegral_le_integral i.norm (ae_of_all _ fun _ => norm_nonneg _))
  rw [HasCompactSupport.integral_Iic_deriv_eq hf cf] at a
  simp_rw [e] at a
  simpa only [f,map_zero,add_zero] using a

variable [MeasureSpace E] [MeasureSpace F] [BorelSpace E] [BorelSpace F]
    [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)]
    [SFinite (volume : Measure F)]

theorem slice_prod {L : E →L[ℝ] C2} {R : F →L[ℝ] C2} {l m : List C2}
    (a : SliceBound L l) (b : SliceBound R m) (il : Injective L)
    (ip : Injective (L.coprod R)) : SliceBound (L.coprod R) (l ++ m) := by
  intro B sm c x
  obtain ⟨sl,cl⟩ := mixed_regular l sm c
  obtain ⟨st,ct⟩ := mixed_regular (l ++ m) sm c
  have integ : Integrable (fun u => ‖mixedTwo (l ++ m) B (x + (L.coprod R) u)‖)
      ((volume : Measure E).prod (volume : Measure F)) :=
    (st.continuous.comp (continuous_const.add (L.coprod R).continuous)).norm.integrable_of_hasCompactSupport
      ((slice_compact _ ip x ct).comp_left norm_zero)
  have li : Integrable (fun u => ‖mixedTwo l B (x + L u)‖) :=
    (sl.continuous.comp (continuous_const.add L.continuous)).norm.integrable_of_hasCompactSupport
      ((slice_compact _ il x cl).comp_left norm_zero)
  refine (a B sm c x).trans ?_
  rw [Measure.volume_eq_prod,integral_prod _ integ]
  apply integral_mono li integ.integral_prod_left
  intro u
  simpa only [mixed_append,ContinuousLinearMap.coprod_apply,add_assoc] using b _ sl cl (x + L u)

end Ricci5.Kummer.Forms.IndependentMarking
