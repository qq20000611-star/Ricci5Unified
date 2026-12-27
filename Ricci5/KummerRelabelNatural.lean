import Ricci5.KummerRelabelPull

/-! # Naturality of the heat symbol under nonlinear changes of model vector space -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Relabel

open Kummer.Residual
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {g r : Jet V} {h s : Jet X} {A : X ≃L[ℝ] V} {b : Sharp V} {d : Sharp X}
  {ι : Type*} [Fintype ι]

variable {φ : X → V} {x : X} {f u : V → Form V} {t : X → Form X}

theorem natural {κ : Type*} [Fintype κ] (A : X ≃L[ℝ] V) (a : Frame X ι) (w : Frame V κ)
    (c : ContDiffAt ℝ 3 φ x) (j : Function.Injective (fderiv ℝ φ x))
    (m : ContDiffAt ℝ 2 f (φ x)) (r : ContDiffAt ℝ 2 u (φ x))
    (e : t =ᶠ[𝓝 x] read φ f) (n : ContDiffAt ℝ 2 t x)
    (p : (spatial f (φ x)).Metric b) (q : (spatial t x).Metric d) (y z : X) :
    lich a (spatial t x) d (spatial (read φ u) x) y z =
      lich w (spatial f (φ x)) b (spatial u (φ x)) (fderiv ℝ φ x y) (fderiv ℝ φ x z) := by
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
  have R : ContDiffAt ℝ 2 u (A (h x)) := id.symm ▸ r
  have M : ContDiffAt ℝ 2 f (A (h x)) := id.symm ▸ m
  have P : (spatial f (A (h x))).Metric b := id.symm ▸ p
  have g := (pull A c e).spatial i (smooth M) n J o
  have s := (pull A c (.refl (𝓝 x) (read φ u))).spatial i (smooth R) (read_smooth c r) J o
  have L := metric (carries M) P
  rw [Spatial.pull_lich g L q s,transport (carries M) P L a w (carries R),id]
  exact congrArg₂ (lich w (spatial f (φ x)) b (spatial u (φ x))) (l y) (l z)

end Ricci5.Relabel
