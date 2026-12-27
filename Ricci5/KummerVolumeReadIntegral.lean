import Ricci5.KummerVolumeReadPath

/-! # Differentiating the projected tensor at positive area -/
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

theorem pull_rate (h : ∀ᶠ s in 𝓝 t, State B d₀ G₀ G₁ D s) (L : Profile) :
    HasDerivAt (fun s => pull L (B s) (G₀ s))
      (pull L (B t) (G₁ t) + d₀ t/B t * pull L.step (B t) (G₀ t)) t := by
  obtain ⟨f,i,g⟩ := local_bound L h
  have r := h.self_of_nhds
  let S := {s | State B d₀ G₀ G₁ D s ∧ ∀ y : EulerShell, coords y ∈ ALE.box →
    |change L B d₀ G₀ G₁ s y| ≤ f y}
  have m : S ∈ 𝓝 t := h.and g
  have v := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun s => value L (B s) (G₀ s)) (F':=change L B d₀ G₀ G₁) m
    (h.mono fun _ q => (major q.base L).aestronglyMeasurable)
    (major r.base L) (r.change_int L).aestronglyMeasurable
    (ae_chart.mono fun y z s b => b.2 y z) i
    (ae_chart.mono fun _ z _ b => b.1.loc L z)
  have e : (∫ y, change L B d₀ G₀ G₁ t y ∂fixed) =
      pull L (B t) (G₁ t) + d₀ t/B t * pull L.step (B t) (G₀ t) := by
    simp only [change]
    rw [integral_add (major r.speed L) ((major r.base L.step).const_mul _),integral_const_mul]
    rfl
  exact v.2.congr_deriv e

end Ricci5.VolumeRead
