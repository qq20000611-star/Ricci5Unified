import Ricci5.KummerVolumeReadEntry

/-! # Measurability for actual smooth fields on the open chart, regardless of seam values -/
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

def OpenField (Q : Space4 → Mat4) := ∀ x ∈ chart 0, ContinuousAt Q x

theorem adapt_cont (e : OpenField Q) (p : 0 < b) (m : x ∈ chart 0) :
    ContinuousAt (adapt b Q) x := by
  have h : Continuous (E b) := continuous_matrix fun i j => (ALE.E_smooth p i j).continuous
  have c : ContinuousAt (fun y => (E b y)⁻¹) x := by
    apply (continuousAt_matrix_inv (E b x) _).comp (f:=E b) h.continuousAt
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext z; exact Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp (ALE.E_invert p m))
  have t : ContinuousAt (fun y => ((E b y)⁻¹)ᵀ) x :=
    (continuous_id (X:=Mat4)).matrix_transpose.continuousAt.comp c
  exact (t.mul (e _ m)).mul c

theorem measurable (e : OpenField Q) (p : 0 < b) (L : Profile) :
    AEStronglyMeasurable (value L b Q) fixed := by
  have k : ∀ᵐ y ∂fixed, coords y ∈ chart 0 := ae_chart.mono fun _ m => m.1
  have l : fixed.restrict (coords ⁻¹' chart 0) = fixed := Measure.restrict_eq_self_of_ae_mem k
  have c : Continuous (fun w => rad b w) := by unfold rad; fun_prop
  have m : Continuous (fun w => amp b w) :=
    continuous_const.div (c.pow 4) (fun w => pow_ne_zero _ (ALE.rad_pos p w).ne')
  have d : Continuous (fun w => args b w) := by
    unfold args damp
    exact ((continuous_const.mul c).div_const _).prodMk (continuous_const.mul m)
  rw [←l]
  apply ContinuousOn.aestronglyMeasurable _ ((isOpen_chart 0).preimage coords_cont).measurableSet
  intro y h
  apply ContinuousAt.continuousWithinAt
  have v := (continuous_apply (0:Fin 4)).comp coords_cont
  unfold ContinuousAt value
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
  have a := (adapt_cont e p h).comp (f:=coords) coords_cont.continuousAt
  exact (((m.comp v).mul ((L.smooth i j).continuous.comp (d.comp v))).continuousAt).mul
    (((continuous_id (X:=Mat4)).matrix_elem i j).continuousAt.comp a)

end Ricci5.VolumeRead
