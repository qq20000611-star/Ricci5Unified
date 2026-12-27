import Ricci5.KummerRelabelLinear

/-! # Fréchet derivatives on different coordinate vector spaces -/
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

def twist (A : X ≃L[ℝ] V) : Lin (Form V) (Form X) :=
  bundle (fun g => slot2 x y => g (A x) (A y))
    (by intro a b; ext x y; rfl) (by intro r g; ext x y; rfl)

theorem twist_apply (A : X ≃L[ℝ] V) (g : Form V) (x y : X) :
    twist A g x y = g (A x) (A y) := rfl

def field (A : X ≃L[ℝ] V) (f : V → Form V) (x : X) := twist A (f (A x))

variable {f : V → Form V} {x : X}

theorem smooth {n : WithTop ℕ∞} (m : ContDiffAt ℝ n f (A x)) :
    ContDiffAt ℝ n (field A f) x :=
  (twist A).contDiff.contDiffAt.comp x (m.comp x A.contDiff.contDiffAt)

theorem first (m : DifferentiableAt ℝ f (A x)) (z : X) :
    fderiv ℝ (field A f) x z = twist A (fderiv ℝ f (A x) (A z)) := by
  have e := (twist A).hasFDerivAt.comp x (m.hasFDerivAt.comp x A.hasFDerivAt)
  exact DFunLike.congr_fun e.fderiv z

theorem carries (m : ContDiffAt ℝ 2 f (A x)) :
    Carries A (spatial f (A x)) (spatial (field A f) x) := by
  constructor
  · intros; rfl
  · intro t u v
    exact DFunLike.congr_fun (DFunLike.congr_fun (first (m.differentiableAt (by norm_num)) t) u) v
  intro u t v w
  have l : ContDiffAt ℝ 1 (fderiv ℝ f) (A x) := m.fderiv_right (by norm_num)
  have k : ContDiffAt ℝ 1 (fderiv ℝ (field A f)) x := (smooth m).fderiv_right (by norm_num)
  have q := evald (line (k.differentiableAt one_ne_zero) u) t
  have y := (twist A).hasFDerivAt.comp_hasDerivAt 0
    (evald (line (l.differentiableAt one_ne_zero) (A u)) (A t))
  have z := q.unique (y.congr_of_eventuallyEq (by
    filter_upwards [(ray_tendsto x u).eventually (A.continuous.continuousAt.tendsto.eventually
      (m.eventually (by simp)))] with a ha
    simp only [Function.comp_apply]
    rw [first (ha.differentiableAt (by norm_num)),show A (ray x u a) = ray (A x) (A u) a by
      simp only [ray,map_add,map_smul]]))
  exact DFunLike.congr_fun (DFunLike.congr_fun z v) w

end Ricci5.Relabel
