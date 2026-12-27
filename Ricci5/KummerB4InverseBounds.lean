import Ricci5.KummerB4Elliptic
import Ricci5.KummerB4Nearby

/-! # Hölder control and perturbation of the inverse metric -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {I : Type*} {d : Grid I} {w u : I → ℝ}

omit [FiniteDimensional ℝ V] in
theorem DualAt.sub {A B : Form V} {b r : Sharp V} (e : DualAt A b) (h : DualAt B r) :
    b - r = -b.comp ((A-B).comp r) := by
  ext x
  simp only [sub_apply,neg_apply,ContinuousLinearMap.comp_apply,h.2,map_sub,e.1]
  abel

variable {A B : Points I → Form V} {b r : Points I → Sharp V}

omit [FiniteDimensional ℝ V] in
theorem H.inverse (h : H d 1 A) (e : ∀ x, DualAt (A x) (b x))
    {C : ℝ} (p : 1 ≤ C) (bound : ∀ x, ‖b x‖ ≤ C) : H d 1 b := by
  have cp : 0 ≤ C := zero_le_one.trans p
  have c : 1 ≤ h.cost*C := one_le_mul_of_one_le_of_one_le h.one p
  refine ⟨C*(h.cost*C),one_le_mul_of_one_le_of_one_le p c,?_,?_⟩
  · intro x
    simpa using (bound x).trans (le_mul_of_one_le_right cp c)
  intro i
  rw [(e _).sub (e _),norm_neg,Pi.one_apply,mul_one]
  have l := (ContinuousLinearMap.opNorm_comp_le (A (i,true) - A (i,false)) (b (i,false))).trans
    (mul_le_mul (h.diff_one i) (bound _) (norm_nonneg _) (mul_nonneg h.pos.le (d.nonneg i)))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (bound _) l (norm_nonneg _) cp).trans ?_)
  exact le_of_eq (by ring)

theorem Nearby.inverse (a : Nearby d w A B) (h : H d 1 b) (k : H d 1 r)
    (s : ∀ x, DualAt (A x) (b x)) (t : ∀ x, DualAt (B x) (r x)) : Nearby d w b r := by
  refine ⟨h,k,?_⟩
  have m := a.dist.normalize_pair (P:=fun L R => L.comp R) k (by fun_prop)
    (by intro x y L R; ext; simp [smul_smul,mul_comm])
  rw [mul_one] at m
  have n := h.normalize_pair (P:=fun L R => L.comp R) m (by fun_prop)
    (by intro x y L R; ext; simp [smul_smul,mul_comm])
  rw [one_mul] at n
  exact n.neg.congr fun x => ((s x).sub (t x)).symm

omit [FiniteDimensional ℝ V] in
theorem H.elliptic (h : H d 1 A) (s : ∀ x, DualAt (A x) (b x))
    {c : ℝ} (hc : 0 < c) (m : ∀ x, Elliptic c (A x)) : H d 1 b :=
  h.inverse s (le_max_left 1 c⁻¹) fun x =>
    ((m x).inverse_bound hc (s x)).trans (le_max_right _ _)

end Ricci5.Kummer.Residual
