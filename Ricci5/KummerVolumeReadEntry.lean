import Ricci5.KummerVolumeReadProfile

/-! # Differentiation of a moving-mode coefficient without differentiating the Euler coordinates -/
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

def entry (L : Profile) (b : ℝ) (Q : Space4 → Mat4) (x : Space4) (i j : Fin 4) :=
  amp b (x 0) * L.coeff i j (args b (x 0)) * adapt b Q x i j

def value (L : Profile) (b : ℝ) (Q : Space4 → Mat4) (y : EulerShell) :=
  ∑ i, ∑ j, entry L b Q (coords y) i j

def pull (L : Profile) (b : ℝ) (Q : Space4 → Mat4) := ∫ y, value L b Q y ∂fixed

theorem value_first (b : ℝ) (w₀ : Spin) (Q : Space4 → Mat4) (y : EulerShell) :
    value (Profile.first w₀) b Q y =
      integrand b (ExactCut.mask (opening b)) w₀ Q (coords y) := by
  simp only [value,entry,Profile.first,integrand,ExactCut.mask,args,contract,colDot,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ordinary (ha : 0 < a) (Q : Space4 → Mat4) (w₀ : Spin) :
    ALE.moment a w₀ (localizeMat (a^2) (ExactCut.mask (opening (a^2))) Q) =
      pull (Profile.first w₀) (a^2) Q := by
  rw [moment_fixed ha,pull]
  simp only [value_first]

theorem entry_rate (p : 0 < B t) (h : x ∈ chart 0) (k : HasDerivAt B d t)
    (e : Rate (fun y => G y x) (Q x) t) (L : Profile) (i j : Fin 4) :
    HasDerivAt (fun y => entry L (B y) (G y) x i j)
      (entry L (B t) Q x i j + d/B t * entry L.step (B t) (G t) x i j) t := by
  have r := state_rate (w:=x 0) ((L.smooth i j).differentiable (by simp) _) p k
  apply (((amp_rate p k (x 0)).mul r).mul (derivative p h k e i j)).congr_deriv
  simp only [Pi.mul_apply,entry,Profile.step]
  simp only [args,damp]
  field_simp
  ring

theorem value_rate (p : 0 < B t) (h : coords y ∈ chart 0) (k : HasDerivAt B d t)
    (e : Rate (fun z => G z (coords y)) (Q (coords y)) t) (L : Profile) :
    HasDerivAt (fun z => value L (B z) (G z) y)
      (value L (B t) Q y + d/B t * value L.step (B t) (G t) y) t := by
  simp only [value,Finset.mul_sum,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => entry_rate p h k e L i j

end Ricci5.VolumeRead
