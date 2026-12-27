import Ricci5.KummerMarkPairing

/-! # Recovering smooth real bilinear forms from their quadratic values -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {f g : E → Spin} {A B : E → C2} {c : E → ℝ}
  {n : WithTop ℕ∞}

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem linear_smooth {G : E → X →L[ℝ] F}
    (h : ∀ v, ContDiffAt ℝ n (fun z => G z v) p₀) : ContDiffAt ℝ n G p₀ := by
  let B := Module.finBasis ℝ X
  let L := fun i => ContinuousLinearMap.smulRightL ℝ X F (B.coord i).toContinuousLinearMap
  have eq : G = fun z => ∑ i, L i (G z (B i)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    have e := congrArg (G z) (B.sum_repr v)
    simp only [map_sum,map_smul] at e
    rw [←e,_root_.sum_apply]
    rfl
  rw [eq]
  exact ContDiffAt.sum (fun i _ => (L i).contDiff.contDiffAt.comp _ (h (B i)))

def Symm (G : Kummer.Residual.Form X) := ∀ x y, G x y = G y x

omit [FiniteDimensional ℝ X] in
theorem Symm.polar {G : Kummer.Residual.Form X} (h : Symm G) (x y : X) :
    G x y = (G (x+y) (x+y) - G x x - G y y) / 2 := by
  simp only [map_add,add_apply,h y x]
  ring

theorem form_smooth {G : E → Kummer.Residual.Form X}
    (s : ∀ z, Symm (G z)) (h : ∀ x, ContDiffAt ℝ n (fun z => G z x x) p₀) :
    ContDiffAt ℝ n G p₀ := by
  apply linear_smooth
  intro x
  apply linear_smooth
  intro y
  have e : (fun z => G z x y) =
      fun z => (G z (x+y) (x+y) - G z x x - G z y y) / 2 := funext fun z => (s z).polar x y
  rw [e]
  exact (((h _).sub (h _)).sub (h _)).div_const _

omit [FiniteDimensional ℝ X] in
theorem Symm.ext {G H : Kummer.Residual.Form X} (g : Symm G) (h : Symm H)
    (e : ∀ x, G x x = H x x) : G = H := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  rw [g.polar x y,h.polar x y,e,e,e]

end Ricci5.Mark
