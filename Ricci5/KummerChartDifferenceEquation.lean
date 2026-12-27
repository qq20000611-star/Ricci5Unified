import Ricci5.KummerMongeDifferences

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local Euclidean difference equation on an individual Kummer chart.
Both endpoints use the same potential function and the same constant density. -/
noncomputable section
open Set Filter Topology Function Matrix
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity RadialHodge RealGeometry

def chartTotal (P : BackgroundScale) (v : Resolved → ℝ) (i : ChartIndex) [Nonempty i.domain] :
    C2 → ℝ := P.potential i + v ∘ i.chart.symm

theorem chartTotal_smoothAt (P : BackgroundScale) {v : Resolved → ℝ}
    (sm : ∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val)
    (i : ChartIndex) [Nonempty i.domain] (p : i.domain) :
    ContDiffAt ℝ 2 (chartTotal P v i) p.val :=
  ((P.potential_smooth i).contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).add
    (sm _ (i.atParam p))

theorem chartTotal_determinant (P : BackgroundScale) {v : Resolved → ℝ} {m : ℝ}
    (sm : ∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val)
    (eqn : ∀ y, mongeDensity P v 1 y=m*(P.relativeDensity y)⁻¹)
    (i : ChartIndex) [Nonempty i.domain] (p : i.domain) (ha : i.param p∈i.active P.S) :
    (leviJet (secondJet (chartTotal P v i) p.val)).determinant=m*Complex.normSq i.areaCoefficient :=
  active_total_determinant (i.atParam p) (sm _ _) ha (eqn _)

abbrev averagedMatrix (u : C2 → ℝ) (p h : C2) :=
  cofactorReal (midpoint (leviJet (secondJet u (p+h))) (leviJet (secondJet u p)))

theorem chart_difference_equation (P : BackgroundScale) {v : Resolved → ℝ} {m : ℝ}
    (sm : ∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val)
    (eqn : ∀ y, mongeDensity P v 1 y=m*(P.relativeDensity y)⁻¹)
    (i : ChartIndex) [Nonempty i.domain] (p : i.domain) {h : C2} (hq : p.val+h∈i.domain)
    (ap : i.param p∈i.active P.S) (aq : i.param ⟨p.val+h,hq⟩∈i.active P.S) :
    let u := chartTotal P v i
    ∑ k, ∑ j, averagedMatrix u p.val h k j*jetEntry (secondJet (shiftedDifference u h) p.val) k j=0 := by
  let q : i.domain := ⟨p.val+h,hq⟩
  exact translated_monge_equation (chartTotal_smoothAt P sm i p) (chartTotal_smoothAt P sm i q)
    ((chartTotal_determinant P sm eqn i q aq).trans (chartTotal_determinant P sm eqn i p ap).symm)

def axesToComplex : R4 ≃L[ℝ] C2 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).trans RealCoordinates.components.symm.toContinuousLinearEquiv

theorem axesToComplex_basis (i : Fin 4) :
    axesToComplex (EuclideanSpace.basisFun (Fin 4) ℝ i)=oriented i := by
  apply RealCoordinates.components.injective
  change RealCoordinates.components (RealCoordinates.components.symm _)=_
  rw [LinearEquiv.apply_symm_apply]
  fin_cases i <;> ext j <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply,Pi.single_apply,RealCoordinates.components_apply,oriented] <;> rfl

theorem secondJet_comp_axes {u : C2 → ℝ} {x : R4} (hu : ContDiffAt ℝ 2 u (axesToComplex x)) (v w : R4) :
    fderiv ℝ (fderiv ℝ (u ∘ axesToComplex)) x v w=secondJet u (axesToComplex x) (axesToComplex v) (axesToComplex w) := by
  let L := axesToComplex.toContinuousLinearMap
  let C := (ContinuousLinearMap.compL ℝ R4 C2 ℝ).flip L
  have near := (hu.of_le (show (1:WithTop ℕ∞)≤2 by norm_num)).eventually (by decide)
  have e : fderiv ℝ (u ∘ axesToComplex) =ᶠ[𝓝 x] fun y => C (fderiv ℝ u (axesToComplex y)) := by
    filter_upwards [axesToComplex.continuous.continuousAt.tendsto.eventually near] with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have d := (hu.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have chain := C.hasFDerivAt.comp x (d.hasFDerivAt.comp x L.hasFDerivAt)
  rw [e.fderiv_eq]
  exact congrArg (fun D : R4 →L[ℝ] R4 →L[ℝ] ℝ => D v w) chain.fderiv

theorem chart_euclidean_difference_equation (P : BackgroundScale) {v : Resolved → ℝ} {m : ℝ}
    (sm : ∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val)
    (eqn : ∀ y, mongeDensity P v 1 y=m*(P.relativeDensity y)⁻¹)
    (i : ChartIndex) [Nonempty i.domain] (x : R4) (hx : axesToComplex x∈i.domain)
    {h : C2} (hq : axesToComplex x+h∈i.domain) (ax : i.param ⟨_,hx⟩∈i.active P.S)
    (aq : i.param ⟨_,hq⟩∈i.active P.S) :
    let u := chartTotal P v i
    let d := shiftedDifference u h ∘ axesToComplex
    ∑ k, ∑ j, averagedMatrix u (axesToComplex x) h k j*
      fderiv ℝ (fderiv ℝ d) x (EuclideanSpace.basisFun (Fin 4) ℝ k) (EuclideanSpace.basisFun (Fin 4) ℝ j)=0 := by
  let u := chartTotal P v i
  have a : ContDiffAt ℝ 2 u (axesToComplex x) := chartTotal_smoothAt P sm i ⟨_,hx⟩
  have b : ContDiffAt ℝ 2 u (axesToComplex x+h) := chartTotal_smoothAt P sm i ⟨_,hq⟩
  have sh : ContDiffAt ℝ 2 (fun p => u (p+h)) (axesToComplex x) :=
    b.comp (axesToComplex x) (contDiffAt_id.add contDiffAt_const)
  have jet := secondJet_comp_axes (x:=x) (u:=shiftedDifference u h) (sh.sub a)
  change ∑ k, ∑ j, averagedMatrix u (axesToComplex x) h k j*
    fderiv ℝ (fderiv ℝ (shiftedDifference u h ∘ axesToComplex)) x
      (EuclideanSpace.basisFun (Fin 4) ℝ k) (EuclideanSpace.basisFun (Fin 4) ℝ j)=0
  calc
    _ = ∑ k, ∑ j, averagedMatrix u (axesToComplex x) h k j*
          jetEntry (secondJet (shiftedDifference u h) (axesToComplex x)) k j := by
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j _
      rw [jet,axesToComplex_basis,axesToComplex_basis]
      rfl
    _ = 0 := chart_difference_equation P sm eqn i ⟨_,hx⟩ hq ax aq

end Ricci5.Kummer.Forms
