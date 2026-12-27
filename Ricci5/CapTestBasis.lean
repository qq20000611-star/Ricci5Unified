import Ricci5.MovingCapMoments

/-! A change of basis in the tests does not change the constrained
subspace. A separate change of insertion basis only changes the
coordinates of the multiplier. No smallness, uniform bounds or
derivatives of the test basis are used here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Matrix.Norms.Operator
namespace Ricci5.PeriodMoments
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem test_basis (U : PeriodMatrix) (q : Fin 3 → H) (w : H) :
    testMap (recombine U q) w=U.mulVec (testMap q w) := by
  funext i
  rw [testMap_apply,recombine]
  change ⟪(∑ j, U i j • q j),w⟫=∑ j,U i j*⟪q j,w⟫
  simp only [sum_inner,real_inner_smul_left]

theorem insert_basis (V : PeriodMatrix) (m : Fin 3 → H) (v : Coeff) :
    synthesize (recombine V m) v=synthesize m (V.transpose.mulVec v) := by
  change (∑ i, v i • (∑ j, V i j • m j))=∑ j,(∑ i,V i j*v i) • m j
  simp only [Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem test_basis_zero {U : PeriodMatrix} (hu : U.det≠0) (q : Fin 3 → H) (w : H) :
    testMap (recombine U q) w=0 ↔ testMap q w=0 := by
  rw [test_basis]
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    (U.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hu))
  exact ⟨fun h => inj (h.trans (Matrix.mulVec_zero _).symm),fun h => by rw [h,Matrix.mulVec_zero]⟩

theorem multipliers_basis {U V : PeriodMatrix} {q m : Fin 3 → H}
    (hu : U.det≠0) (hv : V.det≠0) (ha : (pairingMatrix q m).det≠0) (f : H) :
    V.transpose.mulVec (multipliers (pairingMatrix (recombine U q) (recombine V m))
      (testMap (recombine U q) f))=multipliers (pairingMatrix q m) (testMap q f) := by
  have d : (pairingMatrix (recombine U q) (recombine V m)).det≠0 := by
    rw [pairingMatrix_recombine,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hu ha) hv
  apply multipliers_unique ha
  rw [← insert_basis,←test_basis_zero hu]
  exact test_projected d f

theorem projected_basis {U V : PeriodMatrix} {q m : Fin 3 → H}
    (hu : U.det≠0) (hv : V.det≠0) (ha : (pairingMatrix q m).det≠0) (f : H) :
    projected (recombine U q) (recombine V m) f=projected q m f := by
  rw [projected,insert_basis,multipliers_basis hu hv ha]
  rfl

end Ricci5.PeriodMoments
