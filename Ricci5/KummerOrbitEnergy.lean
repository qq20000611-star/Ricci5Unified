import Ricci5.KummerOrbitLimit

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



def frameDensity (M : IndependentMarking) (y : Resolved) (X : Fin 3 → Two) : ℝ :=
  let F := M.atlas.frame y
  let r := M.pairRows F.index F.parameter.val
  let L := M.markedPlane F.index F.parameter.val
  let v := fun i => (M.wedgeDensity y)⁻¹ *ᵥ r (X i)
  ∑ i, (v i ⬝ᵥ r (X i) + -formPf (X i - L (v i)) / Complex.normSq F.index.areaCoefficient)

theorem frameDensity_cont (M : IndependentMarking) (y : Resolved) :
    Continuous (M.frameDensity y) := by
  let _ := two_finite
  let F := M.atlas.frame y
  let r := M.pairRows F.index F.parameter.val
  let L := M.markedPlane F.index F.parameter.val
  let v := fun (X : Fin 3 → Two) i => (M.wedgeDensity y)⁻¹ *ᵥ r (X i)
  have rc (i) : Continuous (fun X : Fin 3 → Two => r (X i)) :=
    r.continuous_of_finiteDimensional.comp (continuous_apply i)
  have vc (i) : Continuous (fun X => v X i) :=
    (Matrix.toLin' (M.wedgeDensity y)⁻¹).continuous_of_finiteDimensional.comp (rc i)
  apply continuous_finsetSum
  intro i _
  exact ((vc i).dotProduct (rc i)).add
    (((pf_continuous.comp ((continuous_apply i).sub
      (L.continuous_of_finiteDimensional.comp (vc i)))).neg).div_const _)

theorem frameDensity_exact (M : IndependentMarking) (y : Resolved) (u : SmoothPotentialTriple) :
    M.frameDensity y (frameExact u (M.atlas.frame y)) = M.tripleEnergy u.val y := rfl

theorem frameDensity_sub (M : IndependentMarking) (y : Resolved) (b a : SmoothPotentialTriple) :
    M.frameDensity y (frameExact b (M.atlas.frame y) - frameExact a (M.atlas.frame y)) =
      M.tripleEnergy (b.val-a.val) y := by
  let w : SmoothPotentialTriple :=
    ⟨b.val-a.val,fun i => smoothCovector_sub (b.property i) (a.property i)⟩
  have eq : frameExact b (M.atlas.frame y) - frameExact a (M.atlas.frame y) =
      frameExact w (M.atlas.frame y) := by
    funext i
    exact (exactTest_sub_frame (b.property i) (a.property i) (M.atlas.frame y)).symm
  rw [eq]
  rfl

theorem frameDensity_weight (M : IndependentMarking) {a K : ℝ} {u : ℕ → SmoothPotentialTriple}
    (stay : ∀ n, M.WeightedEnergyBall a K (u n)) {y : Resolved} {X : Fin 3 → Two}
    (hu : Tendsto (fun n => frameExact (u n) (M.atlas.frame y)) atTop (𝓝 X)) :
    (physicalWeight a y)^2 * M.frameDensity y X ≤ (K * errorSize a)^2 := by
  apply le_of_tendsto (((M.frameDensity_cont y).continuousAt.tendsto.comp hu).const_mul _)
  exact Eventually.of_forall fun n => stay n y

theorem frameDensity_tail (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (u : ℕ → SmoothPotentialTriple) (X : Resolved → Fin 3 → Two)
    (hu : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => frameExact (u n) (M.atlas.frame y)) atTop (𝓝 (X y)))
    {q D : ℝ} (tail : ∀ n m : ℕ, M.energyGap (u (n+m)) (u n) ≤ q^n * D) (n : ℕ) :
    (∫⁻ y, ENNReal.ofReal (M.frameDensity y (X y - frameExact (u n) (M.atlas.frame y)))
      ∂flatMeasure) ≤ ENNReal.ofReal (q^n * D) := by
  let f (m : ℕ) := M.tripleEnergy ((u (n+m)).val - (u n).val)
  have hi (m) : Integrable (f m) flatMeasure := M.energyGap_integrable h _ _
  let g (m : ℕ) (y : Resolved) := ENNReal.ofReal (f m y)
  have gm (m) : AEMeasurable (g m) flatMeasure := (hi m).aemeasurable.ennreal_ofReal
  have bound (m) : (∫⁻ y, g m y ∂flatMeasure) ≤ ENNReal.ofReal (q^n*D) := by
    unfold g
    rw [←ofReal_integral_eq_lintegral_ofReal (hi m)
      (Eventually.of_forall (fun y => M.tripleEnergy_nonneg h _ y))]
    exact ENNReal.ofReal_le_ofReal (tail n m)
  refine le_trans ?_ ((lintegral_liminf_le' (u:=atTop) gm).trans
    (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall bound))))
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hu] with y hy
  have l : Tendsto (fun m => frameExact (u (n+m)) (M.atlas.frame y)) atTop (𝓝 (X y)) :=
    by simpa only [Function.comp_def,Nat.add_comm n] using hy.comp (tendsto_add_atTop_nat n)
  have z := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((M.frameDensity_cont y).continuousAt.tendsto.comp
    (l.sub_const (frameExact (u n) (M.atlas.frame y))))
  exact (Tendsto.liminf_eq (show Tendsto (fun m => g m y) atTop _ from z.congr
    (fun m => congrArg ENNReal.ofReal (M.frameDensity_sub y (u (n+m)) (u n))))).symm

end Ricci5.Kummer.Forms.IndependentMarking
