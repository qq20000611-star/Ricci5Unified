import Ricci5.KummerVolumeReadDerivative
import Ricci5.KummerVolumeReadParameters

/-! # Closed differential system for the normalized radial variables -/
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

theorem amp_rate (p : 0 < B t) (k : HasDerivAt B d t) (w : ℝ) :
    HasDerivAt (fun y => amp (B y) w)
      (d / B t * amp (B t) w * (1 - 2*damp (B t) w)) t := by
  have u := ALE.rad_pos p w
  refine (ALE.amp_rate k p w).congr_deriv ?_
  unfold ALE.tailRate damp amp
  field_simp

theorem args_rate (p : 0 < B t) (k : HasDerivAt B d t) (w : ℝ) :
    HasDerivAt (fun y => args (B y) w) ((d/B t) • velocity (args (B t) w)) t := by
  have o := opening_pos p
  have f := ((ALE.rad_rate k p w).const_mul 2).div (opening_rate p k) o.ne'
  have l := k.mul (amp_rate p k w)
  apply (f.prodMk l).congr_deriv
  ext <;> simp only [args,velocity,damp,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    field_simp
  ring

theorem state_rate {F : Pair → ℝ} (g : DifferentiableAt ℝ F (args (B t) w))
    (p : 0 < B t) (k : HasDerivAt B d t) :
    HasDerivAt (fun y => F (args (B y) w))
      (d/B t * fderiv ℝ F (args (B t) w) (velocity (args (B t) w))) t := by
  simpa only [map_smul,smul_eq_mul] using!
    g.hasFDerivAt.comp_hasDerivAt t (args_rate p k w)

end Ricci5.VolumeRead
