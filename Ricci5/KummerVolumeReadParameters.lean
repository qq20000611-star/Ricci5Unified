import Ricci5.KummerVolumeReadRatio

/-! # Dimensionless radial position and damping factor for a square-root cutoff -/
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

abbrev Pair := ℝ × ℝ

def opening (b : ℝ) := Real.sqrt (Real.sqrt b)
def damp (b w : ℝ) := b * amp b w
def args (b w : ℝ) := (2*rad b w/opening b,damp b w)
def velocity (p : Pair) : Pair := (p.1 * (p.2/2 - 1/4),2*p.2*(1-p.2))

theorem opening_pos (h : 0 < b) : 0 < opening b := by unfold opening; positivity

theorem opening_pow (h : 0 < b) : opening b ^ 4 = b := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,opening,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt h.le]

theorem opening_rate (p : 0 < B t) (k : HasDerivAt B d t) :
    HasDerivAt (fun y => opening (B y)) (d / B t * opening (B t) / 4) t := by
  have s := Real.sqrt_pos.mpr p
  have z := opening_pos p
  apply ((k.sqrt p.ne').sqrt s.ne').congr_deriv
  change d/(2*Real.sqrt (B t))/(2*opening (B t)) = _
  rw [← show opening (B t)^2 = Real.sqrt (B t) from Real.sq_sqrt s.le]
  field_simp
  rw [opening_pow p]
  ring

theorem args_mem (p : 0 < b) (w : ℝ) : 0 < (args b w).1 ∧ (args b w).2 ∈ Icc (0:ℝ) 1 := by
  have q := ALE.rad_pos p w
  have o := opening_pos p
  simp only [args,damp,amp]
  refine ⟨by positivity,by positivity,?_⟩
  rw [← mul_div_assoc,div_le_one (by positivity),ALE.rad_four]
  nlinarith [sq_nonneg w]

end Ricci5.VolumeRead
