import Ricci5.KummerVolumeReadIntegral

/-! # Two axial derivatives, including both moving test terms -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.VolumeRead

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

open ALE (amp rad sign)
variable {A B : ℝ → ℝ} {G G' : ℝ → Space4 → Mat4}

open ALE (weight E Rate)
variable {c : ℝ} {i j : Fin 4}

open scoped ContDiff
variable {p q : Pair}

variable {L : Profile}

variable {d₀ : ℝ → ℝ} {G₀ G₁ G₂ : ℝ → Space4 → Mat4}

def second (L : Profile) (b z dz : ℝ) (Q T P : Space4 → Mat4) :=
  pull L b P + 2*(z/b)*pull L.step b T +
    (dz/b - (z/b)^2)*pull L.step b Q + (z/b)^2*pull L.step.step b Q

structure Curve (B d₀ : ℝ → ℝ) (G₀ G₁ G₂ : ℝ → Space4 → Mat4) (D d t : ℝ) : Prop where
  first : ∀ᶠ s in 𝓝 t, State B d₀ G₀ G₁ D s
  next : ∀ᶠ s in 𝓝 t, State B d₀ G₁ G₂ D s
  bend : HasDerivAt d₀ d t

theorem Curve.accel (p : Curve B d₀ G₀ G₁ G₂ D d t) (L : Profile) :
    HasDerivAt (deriv (fun s => pull L (B s) (G₀ s)))
      (second L (B t) (d₀ t) d (G₀ t) (G₁ t) (G₂ t)) t := by
  have h := p.first.self_of_nhds
  have v := h.base.pos
  have a := p.bend.div h.deriv v.ne'
  have z := (pull_rate p.next L).add (a.mul (pull_rate p.first L.step))
  refine (z.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [second,Pi.div_apply]
    field_simp
    ring
  filter_upwards [eventually_eventually_nhds.mpr p.first] with s l
  exact (pull_rate l L).deriv

theorem Curve.second_deriv (p : Curve B d₀ G₀ G₁ G₂ D d t) (L : Profile) :
    deriv (deriv (fun s => pull L (B s) (G₀ s))) t =
      second L (B t) (d₀ t) d (G₀ t) (G₁ t) (G₂ t) := (p.accel L).deriv

end Ricci5.VolumeRead
