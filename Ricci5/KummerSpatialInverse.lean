import Ricci5.KummerSpatialFrame

/-! # The Riesz inverse expressed by matrix multiplication -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix
variable {n : ℕ} {x y z p : R n} {A H : Mat n} {g h : R n → Mat n} {i j k l : Fin n}

def sharp (A : Mat n) : Sharp (R n) :=
  bundle (fun f => A⁻¹ *ᵥ (fun i => f (unit i)))
    (by intro f g; exact Matrix.mulVec_add _ (fun i => f (unit i)) (fun i => g (unit i)))
    (by intro r f; exact Matrix.mulVec_smul _ r (fun i => f (unit i)))

theorem sharp_apply (A : Mat n) (f : Dual (R n)) (i : Fin n) :
    sharp A f i = ∑ j, A⁻¹ i j * f (unit j) := rfl

theorem symm (a : A.PosDef) : Mark.Symm (form A) := by
  intro x y
  have e : Aᵀ = A := a.isHermitian
  rw [apply,apply,dotProduct_mulVec,←e,vecMul_transpose,e,dotProduct_comm]

theorem ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Lin (R n) E} (h : ∀ i, f (unit i) = g (unit i)) : f = g := by
  apply ContinuousLinearMap.ext
  intro x
  rw [←expand x]
  simp only [map_sum,map_smul,h]

theorem dual (a : A.PosDef) : DualAt (form A) (sharp A) := by
  have e : IsUnit A.det := isUnit_iff_ne_zero.mpr a.det_pos.ne'
  constructor
  · intro x
    change A⁻¹ *ᵥ (fun i => form A x (unit i)) = x
    rw [show (fun i => form A x (unit i)) = A *ᵥ x from
      funext fun i => (symm a x _).trans (row A i x),mulVec_mulVec,nonsing_inv_mul _ e,one_mulVec]
  · intro f
    apply ext
    intro i
    rw [symm a,row]
    change (A *ᵥ (A⁻¹ *ᵥ (fun j => f (unit j)))) i = _
    rw [mulVec_mulVec,mul_nonsing_inv _ e,one_mulVec]

theorem positive (a : A.PosDef) (x : R n) (p : x ≠ 0) : 0 < form A x x := by
  simpa only [apply,star_trivial] using (posDef_iff_dotProduct_mulVec.mp a).2 p

end Ricci5.Spatial
