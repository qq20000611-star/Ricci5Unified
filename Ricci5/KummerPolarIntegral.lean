import Ricci5.KummerPolarAffine
import Ricci5.KummerShiftReduction

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Combining flat cap measure, polar Jacobian and angular slicing. -/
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


open Hopf Metric EHBolt Ricci5.EguchiHanson

theorem patch_integral (P : BackgroundScale) (b : Tip) {F : Resolved → ℝ}
    (hi : Integrable F flatMeasure) :
    IntegrableOn (polarSlice P.a (F ∘ northInv b)) (radiiCell P.a P.S) ∧
    (∫ y in corePatch b P.S, F y ∂flatMeasure) =
      1/2 * ∫ r in radiiCell P.a P.S, polarSlice P.a (F ∘ northInv b) r := by
  obtain ⟨hg,eg⟩ := patch_affine P b hi
  have hw : MeasurePreserving windowLinear volume windowHaar :=
    ⟨windowLinear.continuous.measurable,rfl⟩
  have emb := windowLinear.toHomeomorph.measurableEmbedding
  have hp := (hw.restrict_preimage_emb emb (affineCell P.S)).integrable_comp_of_integrable hg
  obtain ⟨hd,ed⟩ := polar_change P.ha P.hS (F ∘ northInv b) hp
  obtain ⟨hs,es⟩ := split_integral hd
  refine ⟨hs,eg.trans (congrArg (fun t : ℝ => 1/2 * t) ?_)⟩
  exact (hw.setIntegral_preimage_emb emb (F ∘ northInv b) (affineCell P.S)).symm.trans
    (ed.trans es)

theorem radial_cell_meas (a S : ℝ) : MeasurableSet (radiiCell a S) :=
  (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt ((measurable_id.pow_const 4).sub measurable_const) measurable_const)

theorem patch_slice (M : IndependentMarking) (β : SmoothPotentialTriple) (k A R : ℝ)
    (b : Tip) (j : Fin 3) {r : ℝ}
    (hr : r ∈ radiiCell (M.tip b).scale.a (M.tip b).scale.S) :
    M.capFlux β k A R ((b,j),r) = 1/2 * polarSlice (M.tip b).scale.a
      (M.cutEnergyFlux (shiftedCut k A R) (β.val j) ∘ northInv b) r := by
  let P := (M.tip b).scale
  unfold capFlux polarSlice Link.integral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_regular_angle] with z hz
  have hx : coords r z ∈ EguchiHanson.chart P.a := ⟨hr.1,hz⟩
  have hy := euler_inside P hx hr.2
  have e : northInv b (eulerPoint P.a (coords r z)) = chartParam b false ⟨_,hy⟩ :=
    @ChartIndex.chart_symm_param _ (.cap b false) ⟨boltParameter 0⟩ ⟨_,hy⟩
  change eulerFluxDensity M k A R P.a r b false (β.val j) z =
    1/2 * polarDensity P.a _ (coords r z)
  simp only [eulerFluxDensity,dite_eq_left hy,polarDensity,Function.comp_apply,e]
  change r^3 * Real.sin z.1 / 4 * _ = 1/2 * (r^3 * Real.sin z.1 / 2 * _)
  ring

end Ricci5.Kummer.Forms.IndependentMarking
