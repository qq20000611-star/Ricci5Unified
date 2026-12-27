import Ricci5.KummerCoulombScalar

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Weak surjectivity of the full augmented system for arbitrary smooth data.
The solution is a finite L² combination of exact forms plus a smooth exact correction. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open Matrix

theorem basisTerm_smooth (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (v : Period) : SmoothRows (M.basisTerm v) := by
  intro i
  have sm (j : Fin 3) : ScalarSmoothOnK3 (fun y => M.wedgeDensity y i j * v j) := by
    apply ContMDiff.mul _ contMDiff_const
    intro y
    obtain ⟨b,hb⟩ := M.local_gram h y
    let P := (M.tip b).scale
    have a : ScalarSmoothOnK3 (fun z => raw (P.relativeDensity z) (p b) i j) :=
      contMDiff_const.add ((((RealGeometry.density_smooth P).sub contMDiff_const).mul
        contMDiff_const).mul contMDiff_const)
    apply (a y).congr_of_eventuallyEq
    filter_upwards [hb] with z hz
    rw [hz]
  simp only [basisTerm,mulVec,dotProduct,Fin.sum_univ_three]
  exact ((sm 0).add (sm 1)).add (sm 2)

theorem weak_exact_shift (M : IndependentMarking) {a : RealCovector}
    {u : Resolved → Period} (ha : M.WeakEquation u a) (r : Probe) :
    M.WeakEquation u (a - scalarDifferential M.atlas r.val) := by
  intro f hf
  have eq : M.dualDensity f (a - scalarDifferential M.atlas r.val) =
      fun y => M.dualDensity f a y - M.rowTest f r.val y := by
    funext y
    let F := M.atlas.frame y
    have e : covChart (a - scalarDifferential M.atlas r.val) F.index F.parameter.val =
        covChart a F.index F.parameter.val - chartTest M.atlas r.val y := by
      apply ContinuousLinearMap.ext
      intro v
      rw [covChart_eval,_root_.sub_apply,covChart_eval]
      change a y _ - scalarDifferential M.atlas r.val y _ = _
      rw [←covChart_eval (scalarDifferential M.atlas r.val) F v,scalarDifferential_eval M.atlas r.property F]
      rfl
    unfold dualDensity rowTest
    dsimp only
    rw [e,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub,sub_div,M.jacobian_formula (hf i) r.property]
  have ij := (M.rowTest_smooth hf r.property).continuous.integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  rw [eq]
  refine ⟨(ha f hf).1.sub ij,?_⟩
  rw [integral_sub (ha f hf).1 ij,M.rowTest_vanish hf r,sub_zero]
  exact (ha f hf).2

def WeakAugmented (M : IndependentMarking) (g : GaugeMetric) (a : RealCovector)
    (f : Resolved → ℝ) (u : Resolved → Period) (c : ℝ) (v : Period) : Prop :=
  M.WeakScalar g a f c ∧ M.WeakEquation (u - M.basisTerm v) a

theorem weak_augmented_classical (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (g : GaugeMetric) {a : RealCovector} (ha : SmoothCovector a)
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f)
    {u : Resolved → Period} (hu : SmoothRows u) (c : ℝ) (v : Period) :
    M.WeakAugmented g a f u c v ↔
      M.ScalarEquation (M.dualFlux g a) f c ∧ M.pairedDerivative a + M.basisTerm v = u := by
  have sm : SmoothRows (u - M.basisTerm v) := fun i => (hu i).sub (M.basisTerm_smooth h v i)
  rw [WeakAugmented,M.weak_scalar_classical h g ha hf,M.weak_classical_iff ha sm,eq_sub_iff_add_eq]

theorem weak_augmented_coefficients (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) {g : GaugeMetric} {a : RealCovector}
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {u : Resolved → Period} (hu : SmoothRows u)
    {c : ℝ} {v : Period} (e : M.WeakAugmented g a f u c v) :
    c = M.scalarCoeff f ∧ v = harmonicCoeff p u := by
  have hi (i) : Integrable (fun y => u y i) flatMeasure :=
    (hu i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨M.weak_scalar_coeff h hp hf e.1,(M.zero_moment_iff h hp hi v).mp e.2.zero_moment⟩

theorem weak_augmented_solve (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {u : Resolved → Period} (hu : SmoothRows u) :
    ∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure) (r : Probe),
      M.WeakAugmented g (weakForm M.atlas w - scalarDifferential M.atlas r.val)
        f u (M.scalarCoeff f) (harmonicCoeff p u) := by
  have hi (i) : Integrable (fun y => u y i) flatMeasure :=
    (hu i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have sm : SmoothRows (M.removeMoments p u) :=
    fun i => (hu i).sub (M.basisTerm_smooth h (harmonicCoeff p u) i)
  have z : moment (M.removeMoments p u) = 0 := (M.zero_moment_iff h hp hi _).mpr rfl
  obtain ⟨S,w,eq,hc⟩ := M.coulomb_solve h g gap sm z
  obtain ⟨r,hs⟩ := M.weak_scalar_fix h hp g hc hf
  exact ⟨S,w,r,hs,M.weak_exact_shift eq r⟩

end Ricci5.Kummer.Forms.IndependentMarking
