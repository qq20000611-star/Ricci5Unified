import Ricci5.KummerFlatFrame
import Ricci5.KummerFlatWindowIntegral
import Ricci5.KummerLatticeModel
import Ricci5.KummerCapVolumeIntegral

/-! The input Euclidean metric, volume and lattice in the coordinates of the model. -/
noncomputable section
open Function Set
open scoped Quaternion InnerProductSpace
namespace Ricci5.Kummer
open Forms CanonicalForm PeriodFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace FlatHyperKahler
open Forms.IndependentMarking Hopf MeasureTheory
variable (H : FlatHyperKahler V)

def axes : Source ≃L[ℝ] V :=
  (windowLinear.trans quat).trans H.frame.toContinuousLinearEquiv

theorem axes_norm (x : Source) : ‖H.axes x‖^2 = mass x := by
  change ‖H.frame (quat (windowLinear x))‖^2 = _
  rw [H.frame.norm_map,sq,←Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  rfl

def isometry : CapVolume.EuclideanFour ≃ₗᵢ[ℝ] V where
  toLinearEquiv := ((EuclideanSpace.equiv (Fin 4) ℝ).trans H.axes).toLinearEquiv
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply (H.axes_norm (WithLp.ofLp x)).trans
    rw [EuclideanSpace.norm_sq_eq]
    simp [mass,Fin.sum_univ_four,Real.norm_eq_abs,sq_abs,add_assoc]

theorem axes_preserving [MeasurableSpace V] [BorelSpace V] :
    MeasurePreserving H.axes volume volume :=
  H.isometry.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 4))

abbrev lattice (L : Submodule ℤ V) := ZLattice.comap ℝ L H.axes.toLinearMap

theorem mem_lattice (L : Submodule ℤ V) (x : Source) :
    x ∈ H.lattice L ↔ H.axes x ∈ L := Iff.rfl

variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

abbrev periodMap := PeriodMap.ofLattice (H.lattice L)

theorem lengthUnit_four [MeasurableSpace V] [BorelSpace V] :
    (H.periodMap L).lengthUnit ^ 4 = ZLattice.covolume L :=
  (PeriodMap.volume_ofLattice _).trans (ZLattice.covolume_comap L volume volume H.axes_preserving)

def coords (l : ℝ) (x : V) := l⁻¹ • windowLinear (H.axes.symm x)

theorem coords_apply (l : ℝ) (x : V) :
    H.coords l x = l⁻¹ • quat.symm (H.frame.symm x) := by
  change l⁻¹ • windowLinear (windowLinear.symm (quat.symm (H.frame.symm x))) = _
  rw [windowLinear.apply_symm_apply]

theorem flat_pull [FlatShape] (i : Fin 3) (x y : V) :
    euclidean (component i) (quat.symm (H.frame.symm x)) (quat.symm (H.frame.symm y)) =
      H.form i x y := by
  rw [euclidean_quaternion (e:=component i) rfl,quat.apply_symm_apply,quat.apply_symm_apply,
    ←H.frame_form,H.frame.apply_symm_apply,H.frame.apply_symm_apply]

end FlatHyperKahler
end Ricci5.Kummer
