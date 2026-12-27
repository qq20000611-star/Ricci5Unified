import Ricci5.KummerAdjointProbes

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The fixed-fibre bound on the source functional in the L² norm of
the formal adjoint, with no closed-range or solvability hypothesis. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

def rowFunctional (u : Resolved → Period) (f : RowFunctions) :=
  ∫ y, ∑ i, f i y * u y i ∂flatMeasure

theorem rowFlux_exists (P : BackgroundScale) {u : Resolved → Period}
    (hu : SmoothRows u) (hm : moment u = 0) :
    ∃ V : FluxTriple, (∀ i, SmoothFlux (V i)) ∧
      ∀ f : RowFunctions, (∀ i, ScalarSmoothOnK3 (f i)) →
        Continuous (sourceFlux P V f) ∧
        (∫ y, sourceFlux P V f y ∂flatMeasure) = -rowFunctional u f := by
  have aux (i : Fin 3) : ∃ v : RealFlux, SmoothFlux v ∧ IsFlatDivergence v (fun y => u y i) := by
    obtain ⟨w,hw⟩ := solve_density_flux P (smoothMetric P) (hu i) (congrFun hm i)
    exact ⟨_,densityFlux_smooth P _ (scalarDifferential_smooth P w.contMDiff),hw⟩
  choose V hv hd using aux
  refine ⟨V,hv,?_⟩
  intro f hf
  have c (i) : Continuous (fluxTest P (f i) (V i)) := by
    have ce := divergence_continuous (cutFlux_smooth (hv i) (hf i))
      (cutFlux_product P (hv i) (hd i) (hf i))
    have e : fluxTest P (f i) (V i) =
        fun y => weightedDiv P (f i) (V i) (fun x => u x i) y - f i y * u y i := by
      funext y; simp [weightedDiv]
    rw [e]
    exact ce.sub ((hf i).continuous.mul (hu i).continuous)
  refine ⟨continuous_finsetSum _ (fun i _ => c i),?_⟩
  have integ {g : Resolved → ℝ} (hg : Continuous g) : Integrable g flatMeasure :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iu (i : Fin 3) : Integrable (fun y => f i y * u y i) flatMeasure :=
    integ ((hf i).continuous.mul (hu i).continuous)
  unfold sourceFlux rowFunctional
  rw [integral_finsetSum _ (fun i _ => integ (c i)),integral_finsetSum _
    (fun i _ => iu i),←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => flux_integration_by_parts P (hv i) (hd i) (hf i)

theorem row_functional_bound (M : IndependentMarking)
    (gap : ∀ y, adjointGap (M.wedgeDensity y)) {u : Resolved → Period}
    (hu : SmoothRows u) (hm : moment u = 0) :
    ∃ (S : Finset Probe) (K : ℝ), 0 < K ∧ ∀ f : RowFunctions,
      (∀ i, ScalarSmoothOnK3 (f i)) →
      (rowFunctional u f)^2 ≤ K^2 * ∑ j ∈ S, ∫ y, (M.rowTest f j.val y)^2 ∂flatMeasure := by
  obtain ⟨V,hv,sol⟩ := rowFlux_exists M.atlas hu hm
  obtain ⟨t,b,hb⟩ := M.global_probes gap hv
  let K := probeWeight b
  refine ⟨b.2,K,probeWeight_pos b,?_⟩
  intro f hf
  let F := sourceFlux M.atlas V f
  let d := M.cyclicIntegralDensity f
  let R (j : Probe) (y) := (M.rowTest f j.val y)^2
  let l := rowFunctional u f
  obtain ⟨cf,ef⟩ := sol f hf
  obtain ⟨cd,ed⟩ := M.cyclic_stokes hf
  have cr (j : Probe) : Continuous (R j) := (M.rowTest_smooth hf j.property).continuous.pow 2
  have integ {g : Resolved → ℝ} (hg : Continuous g) : Integrable g flatMeasure :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have idt : Integrable (fun y => t * d y) flatMeasure := (integ cd).const_mul t
  have ir : Integrable (fun y => ∑ j ∈ b.2, R j y) flatMeasure :=
    integ (continuous_finsetSum _ fun j _ => cr j)
  have point (y) : (-2*l) * F y - l^2 ≤ K * (t * d y + K * ∑ j ∈ b.2, R j y) :=
    le_trans (show (-2*l) * F y - l^2 ≤ (F y)^2 from by nlinarith [sq_nonneg (F y+l)])
      (hb y f hf)
  have h := integral_mono (μ:=flatMeasure)
    (show Integrable (fun y => (-2*l) * F y - l^2) flatMeasure from
      ((integ cf).const_mul _).sub (integrable_const _))
    (show Integrable (fun y => K * (t * d y + K * ∑ j ∈ b.2, R j y)) flatMeasure from
      (idt.add (ir.const_mul K)).const_mul K) point
  change (∫ y, F y ∂flatMeasure) = -l at ef
  change (∫ y, d y ∂flatMeasure) = 0 at ed
  rw [integral_sub ((integ cf).const_mul (-2*l)) (integrable_const (l^2)),
    integral_const_mul,ef,integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_add idt (ir.const_mul K),integral_const_mul,ed,mul_zero,zero_add,
    integral_const_mul,integral_finsetSum _ (fun j _ => integ (cr j))] at h
  change l^2 ≤ K^2 * ∑ j ∈ b.2, ∫ y, R j y ∂flatMeasure
  linarith only [h]

end Ricci5.Kummer.Forms.IndependentMarking
