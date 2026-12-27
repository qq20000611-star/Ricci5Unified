import Ricci5.KummerA6Divergence

/-! # Absorption of the first order drift with an explicit comparison constant -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Divergence
open Young
open scoped RealInnerProductSpace
variable {H J Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {a b t γ C D η M N : ℝ} {ι : J →L[ℝ] H} {G : J →L[ℝ] Z} {u v : ℝ → J}

theorem absorb (h : 0 < η) (M N x y : ℝ) :
    N*x^2 + M*y*x - η*y^2 ≤ (N+M^2/(4*η))*x^2 := by
  have e := sq_nonneg (M*x-2*η*y)
  field_simp
  nlinarith only [e]

theorem lower (B : Z →L[ℝ] H) (k : ‖B‖ ≤ M) (x : Z) (y : H) :
    ⟪B x,y⟫ ≤ M * ‖x‖ * ‖y‖ :=
  (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm x).trans (mul_le_mul_of_nonneg_right k (norm_nonneg _))) (norm_nonneg _))

variable {L : System J H Z}

structure Elliptic (L : System J H Z) (a b η : ℝ) : Prop where
  pos : 0 < η
  bound : ∀ t ∈ Ioo a b, ∀ w : J,
    η*‖L.grad w‖^2 ≤ ⟪L.principal t (L.grad w), L.grad w⟫

theorem Elliptic.estimate (h : Elliptic L a b η) (i : t ∈ Ioo a b)
    (r : ‖L.drift t‖ ≤ M) (p : ‖L.potential t‖ ≤ N) (w : J) :
    L.op t w w ≤ (N+M^2/(4*η))*pair (L.inc w) (L.inc w) := by
  rw [L.form, show pair (L.inc w) (L.inc w) = ‖L.inc w‖^2 from real_inner_self_eq_norm_sq _]
  refine (sub_le_sub (add_le_add (lower _ p _ _) (lower _ r _ _)) (h.bound _ i w)).trans ?_
  rw [mul_assoc N,←sq]
  exact absorb h.pos M N _ _

theorem Elliptic.difference (h : Elliptic L a b η) (k : Regular L a b) :
    ∃ K : ℝ, ∀ u v : ℝ → J, ∀ t ∈ Ioo a b,
      (L.rhs u t - L.rhs v t) (u t - v t) ≤
        K*pair (L.inc (u t - v t)) (L.inc (u t - v t)) := by
  obtain ⟨M,r⟩ := isCompact_Icc.exists_bound_of_continuousOn k.drift
  obtain ⟨N,p⟩ := isCompact_Icc.exists_bound_of_continuousOn k.potential
  refine ⟨N+M^2/(4*η),?_⟩
  intro u v t i
  rw [System.rhs,System.rhs,add_sub_add_right_eq_sub,←map_sub]
  exact h.estimate i (r _ (Ioo_subset_Icc_self i)) (p _ (Ioo_subset_Icc_self i)) _

end Divergence

end Ricci5.A6
