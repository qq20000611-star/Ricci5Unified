import Ricci5.KummerRowFunctionals

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

theorem paired_scale (M : IndependentMarking) {a : RealCovector} (ha : SmoothCovector a)
    (c : ℝ) : M.pairedDerivative (cutCov (fun _ => c) a) = c • M.pairedDerivative a := by
  funext y
  let F := M.atlas.frame y
  let R := M.pairRows F.index F.parameter.val
  change R (dOne (covChart (cutCov (fun _ => c) a) F.index) F.parameter.val) =
    c • R (dOne (covChart a F.index) F.parameter.val)
  rw [dOne_cut a ha contMDiff_const F,
    show inCoordinates F (fun _ => c) = fun _ => c from rfl,fderiv_fun_const]
  have zero (w : ChartDual) : simpleTwo 0 w = 0 := by
    ext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,simpleTwo_eval]
    simp
  rw [Pi.zero_apply,zero,add_zero,map_smul]

variable {ι : Type} [Fintype ι]

def attainableTests (M : IndependentMarking) {φ : ι → RowFunctions} (hf : SmoothTests φ) :
    Submodule ℝ (ι → ℝ) where
  carrier := {v | ∃ a : RealCovector, SmoothCovector a ∧ testValues φ (M.pairedDerivative a) = v}
  zero_mem' := by
    have hs : SmoothCovector (scalarDifferential M.atlas (fun _ => 0)) :=
      scalarDifferential_smooth _ contMDiff_const
    refine ⟨_,hs,?_⟩
    rw [(M.paired_kernel_iff hs).mpr (scalarDifferential_closed M.atlas contMDiff_const)]
    funext j
    simp [testValues]
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    have hc : SmoothCovector (cutCov (fun _ => -1) b) := cutCov_smooth contMDiff_const hb
    refine ⟨_,smoothCovector_sub ha hc,?_⟩
    rw [M.pairedDerivative_sub ha hc, testValues_sub hf (M.paired_smooth ha) (M.paired_smooth hc),
      M.paired_scale hb,testValues_smul,neg_one_smul,sub_neg_eq_add]
  smul_mem' := by
    rintro c _ ⟨a,ha,rfl⟩
    refine ⟨cutCov (fun _ => c) a,cutCov_smooth contMDiff_const ha,?_⟩
    rw [M.paired_scale ha,testValues_smul]

theorem finite_row_range (M : IndependentMarking) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {φ : ι → RowFunctions} (hf : SmoothTests φ)
    {u : Resolved → Period} (hu : SmoothRows u) (hm : moment u = 0) :
    ∃ a : RealCovector, SmoothCovector a ∧ testValues φ (M.pairedDerivative a) = testValues φ u := by
  change testValues φ u ∈ M.attainableTests hf
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro l hl
  have ann : M.AnnihilatesRows (dualTests φ l) := by
    intro a ha
    rw [←testValues_dual hf (M.paired_smooth ha)]
    exact (Submodule.mem_dualAnnihilator l).mp hl _ ⟨a,ha,rfl⟩
  obtain ⟨c,hc⟩ := (M.smooth_row_cokernel gap (dualTests_smooth hf l)).mp ann
  have hi (i) : Integrable (fun y => u y i) flatMeasure :=
    (hu i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz (i) : (∫ y, u y i ∂flatMeasure) = 0 := congrFun hm i
  rw [testValues_dual hf hu]
  simp only [hc,integral_finsetSum _ (fun i _ => (hi i).const_mul (c i)),integral_const_mul,
    hz,mul_zero,Finset.sum_const_zero]
end Ricci5.Kummer.Forms.IndependentMarking
