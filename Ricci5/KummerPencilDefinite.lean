import Ricci5.KummerPencilInput
import Ricci5.KummerB4Stability

/-! # Open positivity and canonical inverse on arbitrary chart vector spaces -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pencil

open Kummer.Residual
open ALE (Spin)
variable {X W E D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {x : X} {p : Space X} {t r s : ℝ}
variable {u : Stroke} {f : Spin × X → W} {b : Spin} {i : Fin 3}
variable [FiniteDimensional ℝ X] {H : Sheet X} {ι : Type*} [Fintype ι]
    {a : Frame (Space X) ι} {h g : Jet (Space X)} {y z : Space X}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : Form V} {J : Jet V}

def Positive (F : Form V) := ∀ y, y ≠ 0 → 0 < F y y

theorem Positive.dual (e : Positive F) : DualAt F F.inverse := by
  let φ : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Dual V := LinearMap.toContinuousLinearMap
  have fin : Module.finrank ℝ V = Module.finrank ℝ (Dual V) :=
    (Subspace.dual_finrank_eq (K:=ℝ) (V:=V)).symm.trans φ.finrank_eq
  have inj : Function.Injective F.toLinearMap := by
    intro x y h
    change F x = F y at h
    by_contra ne
    have a := e _ (sub_ne_zero.mpr ne)
    rw [map_sub F,h,sub_self,zero_apply] at a
    exact a.false
  have bij : Function.Bijective F.toLinearMap :=
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank fin).mp inj⟩
  let L := (LinearEquiv.ofBijective F.toLinearMap bij).toContinuousLinearEquiv
  have hi : F.inverse = L.symm.toContinuousLinearMap := ContinuousLinearMap.inverse_equiv L
  rw [hi]
  exact ⟨L.symm_apply_apply,L.apply_symm_apply⟩

theorem Positive.metric (e : Positive J.val) (s : J.Sym) : J.Metric J.val.inverse :=
  ⟨s,e,e.dual.2,e.dual.1⟩

theorem Positive.near (e : Positive F) : ∀ᶠ G in 𝓝 F, Positive G := by
  by_cases n : Nontrivial V
  · let f (x : V) := F x x
    have k : Continuous f := by unfold f; fun_prop
    obtain ⟨x,m,b⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) k.continuousOn
    have c : 0 < f x := e x (by intro a; simp [a] at m)
    have g : Elliptic (f x) F := by
      intro y
      by_cases a : y = 0
      · simp [a]
      have l := norm_pos_iff.mpr a
      have j := b (show ‖y‖⁻¹ • y ∈ Metric.sphere (0:V) 1 by
        simp [norm_smul,inv_mul_cancel₀ l.ne'])
      change f x ≤ f _ at j
      rw [show f (‖y‖⁻¹ • y) = ‖y‖⁻¹ * (‖y‖⁻¹ * (F y y)) by simp [f,map_smul]] at j
      rw [← mul_assoc,←mul_inv,inv_mul_eq_div,le_div_iff₀ (by positivity)] at j
      simpa only [sq] using j
    filter_upwards [Metric.ball_mem_nhds F (half_pos c)] with G h
    rw [Metric.mem_ball,dist_eq_norm] at h
    have p := (g.perturb h.le).positive (half_pos c)
    rwa [add_sub_cancel] at p
  have := not_nontrivial_iff_subsingleton.mp n
  exact Eventually.of_forall fun _ x k => (k (Subsingleton.elim _ _)).elim

end Ricci5.Pencil
