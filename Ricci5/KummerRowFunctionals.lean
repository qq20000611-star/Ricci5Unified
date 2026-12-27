import Ricci5.KummerAugmentedCokernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

variable {ι : Type} [Fintype ι]

def SmoothRows (u : Resolved → Period) := ∀ i, ScalarSmoothOnK3 (fun y => u y i)
def SmoothTests (φ : ι → RowFunctions) := ∀ j i, ScalarSmoothOnK3 (φ j i)

def testValues (φ : ι → RowFunctions) (u : Resolved → Period) (j : ι) : ℝ :=
  ∫ y, ∑ i, φ j i y * u y i ∂flatMeasure

theorem test_integrable {φ : ι → RowFunctions} (hf : SmoothTests φ)
    {u : Resolved → Period} (hu : SmoothRows u) (j : ι) :
    Integrable (fun y => ∑ i, φ j i y * u y i) flatMeasure :=
  (continuous_finsetSum Finset.univ (fun i _ => (hf j i).continuous.mul (hu i).continuous))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem testValues_sub {φ : ι → RowFunctions} (hf : SmoothTests φ)
    {u v : Resolved → Period} (hu : SmoothRows u) (hv : SmoothRows v) :
    testValues φ (u-v) = testValues φ u - testValues φ v := by
  funext j
  simp only [testValues,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  exact integral_sub (test_integrable hf hu j) (test_integrable hf hv j)

theorem testValues_smul (φ : ι → RowFunctions) (c : ℝ) (u : Resolved → Period) :
    testValues φ (c • u) = c • testValues φ u := by
  funext j
  simp only [testValues,Pi.smul_apply,smul_eq_mul,mul_left_comm (φ j _ _) c,
    ←Finset.mul_sum,integral_const_mul]

def dualTests (φ : ι → RowFunctions) (l : Module.Dual ℝ (ι → ℝ)) (i : Fin 3) (y : Resolved) :=
  ∑ j, l (Pi.basisFun ℝ ι j) * φ j i y

theorem dualTests_smooth {φ : ι → RowFunctions} (hf : SmoothTests φ)
    (l : Module.Dual ℝ (ι → ℝ)) (i : Fin 3) : ScalarSmoothOnK3 (dualTests φ l i) :=
  ContMDiff.sum (t:=Finset.univ) (fun j _ => contMDiff_const.mul (hf j i))

theorem testValues_dual {φ : ι → RowFunctions} (hf : SmoothTests φ)
    {u : Resolved → Period} (hu : SmoothRows u) (l : Module.Dual ℝ (ι → ℝ)) :
    l (testValues φ u) = ∫ y, ∑ i, dualTests φ l i y * u y i ∂flatMeasure := by
  let c (j : ι) := l (Pi.basisFun ℝ ι j)
  have e (y) : (∑ i, dualTests φ l i y * u y i) =
      ∑ j, c j * ∑ i, φ j i y * u y i := by
    simp only [dualTests,Finset.sum_mul,Finset.mul_sum,mul_assoc,c]
    rw [Finset.sum_comm]
  simp_rw [e]
  rw [integral_finsetSum _ (fun j _ => (test_integrable hf hu j).const_mul (c j))]
  have d := congrArg l ((Pi.basisFun ℝ ι).sum_repr (testValues φ u))
  simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] at d
  rw [←d]
  exact Finset.sum_congr rfl (fun j _ =>
    (mul_comm _ _).trans (integral_const_mul _ _).symm)
end Ricci5.Kummer.Forms.IndependentMarking
