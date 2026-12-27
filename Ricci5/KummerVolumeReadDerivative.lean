import Ricci5.KummerVolumeReadRatio

/-! # Differentiating the coframe and the moving tensor at fixed material position -/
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

def slip (i j : Fin 4) := -(sign i + sign j) / 2

theorem rate_const (e : Rate (fun y => G y x) (Q x) t) (b : ℝ) :
    Rate (fun y => adapt b (G y) x) (adapt b Q x) t := by
  have g := ((Rate.const ((E b x)⁻¹)ᵀ t).mul e).mul (Rate.const (E b x)⁻¹ t)
  simp only [Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at g
  exact g

theorem derivative (p : 0 < B t) (h : x ∈ chart 0) (k : HasDerivAt B d t)
    (e : Rate (fun y => G y x) (Q x) t) (i j : Fin 4) :
    HasDerivAt (fun y => adapt (B y) (G y) x i j)
      (adapt (B t) Q x i j +
        slip i j * amp (B t) (x 0) * d * adapt (B t) (G t) x i j) t := by
  have m := (ratio_rate p h.1 k (B t) i).mul (ratio_rate p h.1 k (B t) j)
  have g := m.mul (rate_const e (B t) i j)
  have l (i : Fin 4) : ratio (B t) (B t) (x 0) i = 1 :=
    div_self (weight_pos p h.1 i).ne'
  simp only [Pi.mul_apply,l] at g
  refine (g.congr_deriv (by unfold slip; ring)).congr_of_eventuallyEq ?_
  filter_upwards [k.continuousAt.eventually (lt_mem_nhds p)] with y q
  exact different p q h _ _ _

end Ricci5.VolumeRead
