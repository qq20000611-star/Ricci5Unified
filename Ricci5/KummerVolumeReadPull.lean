import Ricci5.KummerVolumeReadMeasurable
import Ricci5.KummerVolumeReadEnvelope

/-! # Bounded moments of tensor fields with first-order radial decay -/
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

structure Paid (b : ℝ) (Q : Space4 → Mat4) (D : ℝ) : Prop where
  pos : 0 < b
  cost : 0 ≤ D
  regular : OpenField Q
  bound : Bounded b Q D

theorem major (p : Paid b Q D) (L : Profile) :
    Integrable (value L b Q) fixed := by
  obtain ⟨M,_,h⟩ := cap L
  have k := (price_int (Real.sqrt_pos.mpr p.pos)).1
  rw [Real.sq_sqrt p.pos.le] at k
  refine (k.const_mul (M*D)).mono' (measurable p.regular p.pos L) ?_
  filter_upwards [ae_chart] with y m
  exact h p.pos p.cost p.bound _ m

theorem output (L : Profile) : ∃ M > (0:ℝ), ∀ {b D : ℝ} {Q : Space4 → Mat4},
    Paid b Q D → |pull L b Q| ≤ M * Real.sqrt b * D := by
  obtain ⟨C,c,h⟩ := cap L
  refine ⟨C*Real.pi^2,by positivity,?_⟩
  intro b D Q p
  obtain ⟨i,v⟩ := price_int (Real.sqrt_pos.mpr p.pos)
  rw [Real.sq_sqrt p.pos.le] at i v
  unfold pull
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (major p L).norm (i.const_mul (C*D))
    (ae_chart.mono (fun y m => h p.pos p.cost p.bound _ m))).trans ?_
  rw [integral_const_mul,v]
  exact le_of_eq (by ring)

end Ricci5.VolumeRead
