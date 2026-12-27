import Ricci5.KummerOrbitSlice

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

theorem slice_plane (L : (ℝ × ℝ) →L[ℝ] C2) (hi : Injective L) :
    ∃ l : List C2, l.length = 2 ∧ SliceBound L l := by
  let v := L (1,0)
  let w := L (0,1)
  let A := ContinuousLinearMap.toSpanSingleton ℝ v
  let B := ContinuousLinearMap.toSpanSingleton ℝ w
  have eq : A.coprod B = L := by
    apply ContinuousLinearMap.ext
    intro x
    change x.1 • L (1,0) + x.2 • L (0,1) = L x
    rw [←map_smul,←map_smul,←map_add]
    simp
  have hv : v ≠ 0 := fun h => by
    have := hi (show L (1,0) = L 0 by rw [map_zero];exact h)
    simp at this
  have hw : w ≠ 0 := fun h => by
    have := hi (show L (0,1) = L 0 by rw [map_zero];exact h)
    simp at this
  have ia : Injective A := fun _ _ h => smul_left_injective ℝ hv h
  have ib : Injective (A.coprod B) := eq.symm ▸ hi
  refine ⟨[v] ++ [w],rfl,?_⟩
  rw [←eq]
  exact slice_prod (slice_line v hv) (slice_line w hw) ia ib

theorem slice_four :
    ∃ (l : List C2) (D : ℝ), l.length = 4 ∧ 0 < D ∧
    ∀ B : C2 → Two, ContDiff ℝ ∞ B → HasCompactSupport B →
      ‖B 0‖ ≤ D * ∫ x, ‖mixedTwo l B x‖ ∂windowHaar := by
  let E := (ℝ × ℝ) × (ℝ × ℝ)
  let e : E ≃L[ℝ] C2 := Complex.equivRealProdCLM.symm.prodCongr Complex.equivRealProdCLM.symm
  let A := e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))
  let B := e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ))
  have ia : Injective A := fun _ _ h => congrArg Prod.fst (e.injective h)
  have ib : Injective B := fun _ _ h => congrArg Prod.snd (e.injective h)
  have eq : A.coprod B = e.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    change e (x.1,0) + e (0,x.2) = e x
    rw [←map_add,show ((x.1,0):E) + (0,x.2) = x by exact Prod.ext (add_zero _) (zero_add _)]
  have ip : Injective (A.coprod B) := by rw [eq];exact e.injective
  obtain ⟨l,ll,sl⟩ := slice_plane A ia
  obtain ⟨m,ml,sm⟩ := slice_plane B ib
  let μ := (volume : Measure E).map e
  let : (volume : Measure E).IsAddHaarMeasure := by
    unfold E
    simp only [Measure.volume_eq_prod]
    infer_instance
  let : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let D := Measure.addHaarScalarFactor μ windowHaar
  have dp : 0 < D := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨l ++ m,D,by simp [ll,ml],by exact_mod_cast dp,?_⟩
  intro F hf cf
  have le := slice_prod sl sm ia ip F hf cf 0
  simp only [eq,ContinuousLinearEquiv.coe_coe,zero_add] at le
  have c := (mixed_regular (l ++ m) hf cf).1.continuous.norm
  have z : (∫ y, ‖mixedTwo (l ++ m) F y‖ ∂μ) =
      ∫ x : E, ‖mixedTwo (l ++ m) F (e x)‖ :=
    integral_map e.continuous.measurable.aemeasurable c.aestronglyMeasurable
  rw [←z,Measure.isAddLeftInvariant_eq_smul μ windowHaar,integral_smul_nnreal_measure] at le
  exact le

end Ricci5.Kummer.Forms.IndependentMarking
