import Ricci5.KummerFlatShape

/-! A compact set of representatives for the period quotient. -/
noncomputable section
namespace Ricci5.Kummer
open Hopf
variable [flatShapeData : FlatShape]

theorem bounded_wrap_lift (t : Torus) : ∃ p : Source, ‖p‖ ≤ shapeBound ∧ wrap p = t := by
  choose q hq e using fun i => AddCircle.eq_coe_Ico (t i)
  have le : ‖q‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hq i).1] using! (hq i).2.le
  exact ⟨toBasis.symm q,(basis_inv_bound q).trans (mul_le_of_le_one_right shape_pos.le le),
    (wrap_onto_basis q).trans (funext e)⟩

end Ricci5.Kummer
