import Ricci5.KummerRibbonChain

/-! # Ricci curvature of a pullback with different model spaces -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Ribbon

open Kummer.Residual Relabel
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {g r : Jet V} {h s : Jet X} {A : X ≃L[ℝ] V} {b : Sharp V} {d : Sharp X}
  {ι : Type*} [Fintype ι]

variable {φ : X → V} {x : X} {f u : V → Form V} {t : X → Form X}

theorem contraction_read {κ : Type*} [Fintype κ] (A : X ≃L[ℝ] V) (a : Frame X ι) (w : Frame V κ)
    (c : ContDiffAt ℝ 3 φ x)
    (m : ContDiffAt ℝ 2 f (φ x))
    (e : t =ᶠ[𝓝 x] read φ f) (n : ContDiffAt ℝ 2 t x)
    (p : (spatial f (φ x)).Metric b) (q : (spatial t x).Metric d) (y z : X) :
    ricci a (spatial t x) d y z =
      ricci w (spatial f (φ x)) b (fderiv ℝ φ x y) (fderiv ℝ φ x z) := by
  have j : Function.Injective (fderiv ℝ φ x) := by
    apply (injective_iff_map_eq_zero _).2
    intro v l
    by_contra r
    have z := q.positive v r
    change 0 < t x v v at z
    rw [e.self_of_nhds] at z
    change 0 < f (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x v) at z
    simp [l] at z
  let h := A.symm ∘ φ
  have i : ContDiffAt ℝ 3 h x := A.symm.contDiff.contDiffAt.comp x c
  have l (v : X) : A (fderiv ℝ h x v) = fderiv ℝ φ x v := by
    rw [show h = A.symm ∘ φ from rfl,fderiv_comp _ A.symm.differentiableAt
      (c.differentiableAt (by norm_num))]
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.fderiv]
    exact A.apply_symm_apply _
  have k : Function.Injective (fderiv ℝ h x) := by
    intro v w h'
    exact j (by rw [←l,←l,h'])
  let J := Spatial.equiv _ k
  have o : J.toContinuousLinearMap = fderiv ℝ h x := rfl
  have id : A (h x) = φ x := A.apply_symm_apply _
  have M : ContDiffAt ℝ 2 f (A (h x)) := id.symm ▸ m
  have P : (spatial f (A (h x))).Metric b := id.symm ▸ p
  have g := (pull A c e).spatial i (smooth M) n J o
  have L := metric (carries M) P
  rw [g.ricci L q a,contraction (carries M) P L,Green.ric_same (moved A a) w,id]
  exact congrArg₂ (ricci w (spatial f (φ x)) b) (l y) (l z)

end Ricci5.Ribbon
