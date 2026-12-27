import Ricci5.KummerVolumeReadPull

/-! # A common integrable majorant on a neighborhood of any regular phase -/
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

structure State (B d₀ : ℝ → ℝ) (G₀ G₁ : ℝ → Space4 → Mat4) (D t : ℝ) : Prop where
  base : Paid (B t) (G₀ t) D
  speed : Paid (B t) (G₁ t) D
  deriv : HasDerivAt B (d₀ t) t
  area : |d₀ t / B t| ≤ D
  field : ∀ x ∈ ALE.box, Rate (fun s => G₀ s x) (G₁ t x) t

def change (L : Profile) (B d₀ : ℝ → ℝ) (G₀ G₁ : ℝ → Space4 → Mat4) (t : ℝ) (y : EulerShell) :=
  value L (B t) (G₁ t) y + d₀ t / B t * value L.step (B t) (G₀ t) y

variable (L : Profile)

theorem State.loc (p : State B d₀ G₀ G₁ D t) (m : coords y ∈ ALE.box) :
    HasDerivAt (fun s => value L (B s) (G₀ s) y) (change L B d₀ G₀ G₁ t y) t :=
  value_rate p.base.pos m.1 p.deriv (p.field _ m) L

theorem State.change_int (p : State B d₀ G₀ G₁ D t) :
    Integrable (change L B d₀ G₀ G₁ t) fixed :=
  (major p.speed L).add ((major p.base L.step).const_mul _)

theorem local_bound (h : ∀ᶠ s in 𝓝 t, State B d₀ G₀ G₁ D s) :
    ∃ f, Integrable f fixed ∧ ∀ᶠ s in 𝓝 t, ∀ y : EulerShell, coords y ∈ ALE.box →
      |change L B d₀ G₀ G₁ s y| ≤ f y := by
  have p := h.self_of_nhds
  have g := p.base.pos
  have k := p.base.cost
  have z := p.deriv.continuousAt.eventually
    (Ioo_mem_nhds (by linarith : B t/2 < B t) (by linarith : B t < 2*B t))
  have e := (price_int (Real.sqrt_pos.mpr (by positivity : 0 < B t/2))).1
  rw [Real.sq_sqrt (by positivity : 0 ≤ B t/2)] at e
  obtain ⟨M,m,l⟩ := cap L
  obtain ⟨N,n,o⟩ := cap L.step
  refine ⟨_,(e.const_mul (2*B t/(B t/2))).const_mul (M*D+D*(N*D)),?_⟩
  filter_upwards [z,h] with s b d
  intro y a
  have v := price_mono (by positivity : 0 < B t/2) b.1.le b.2.le y
  have c := (l d.base.pos k d.speed.bound y a).trans (mul_le_mul_of_nonneg_left v
    (by positivity : 0 ≤ M*D))
  have f := (o d.base.pos k d.base.bound y a).trans (mul_le_mul_of_nonneg_left v
    (by positivity : 0 ≤ N*D))
  unfold change
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,add_mul,mul_assoc D (N*D)]
  exact add_le_add c (mul_le_mul d.area f (abs_nonneg _) k)

end Ricci5.VolumeRead
