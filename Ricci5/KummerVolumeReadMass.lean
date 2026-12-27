import Ricci5.KummerVolumeReadProduct
import Ricci5.KummerALEBox

/-! # Unrotated tensor moments in a single fixed integration domain -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.VolumeRead

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open CapTest Kato Kummer.Radial Kummer.CapHeat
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

def integrand (b : ℝ) (u : ℝ → ℝ) (w₀ : Spin) (Q : Space4 → Mat4) (x : Space4) :=
  u (rad b (x 0)) * amp b (x 0) * contract (modeMatrix w₀) (adapt b Q x)

theorem test_apply (ha : 0 < a) (m : x ∈ chart a) (Q : Space4 → Mat4) (w₀ : Spin)
    (u : ℝ → ℝ) :
    ALE.test a w₀ (localizeMat (a^2) u Q) x = integrand (a^2) u w₀ Q (fromEuler a x) := by
  have e : rad (a^2) (fromEuler a x 0) = x 0 := ALE.to_from_rad ha m.1
  rw [test_frame ha m]
  simp only [integrand,amp,e,frame,Function.comp_apply,adapt,localizeMat,ALE.inBasis_smul,
    tensorMode,modeAmplitude,scale_contract]
  rw [contract_flip,scale_contract,contract_flip]
  ring

theorem moment_fixed (ha : 0 < a) (Q : Space4 → Mat4) (w₀ : Spin) (u : ℝ → ℝ) :
    ALE.moment a w₀ (localizeMat (a^2) u Q) =
      ∫ y, integrand (a^2) u w₀ Q (coords y) ∂fixed := by
  rw [← integral ha]
  apply integral_congr_ae
  filter_upwards [ae_box ha] with y m
  exact test_apply ha (coords_chart m) _ _ _

theorem testable (ha : 0 < a) (Q : Space4 → Mat4) (u : ℝ → ℝ) :
    ALE.Testable a (localizeMat (a^2) u Q) ↔
      ∀ w₀, Integrable (fun y => integrand (a^2) u w₀ Q (coords y)) fixed := by
  apply forall_congr'
  intro w₀
  rw [← integrable ha]
  apply integrable_congr
  filter_upwards [ae_box ha] with y m
  exact test_apply ha (coords_chart m) _ _ _

theorem ae_chart : ∀ᵐ y ∂fixed, coords y ∈ ALE.box := by
  rw [← mapped one_pos]
  apply ae_map_iff (equiv one_pos).measurable.aemeasurable _ |>.mpr
  · filter_upwards [ae_box one_pos] with y m
    rw [image one_pos m]
    exact ALE.box_mem one_pos m
  · unfold ALE.box
    exact (((isOpen_chart 0).preimage coords_cont).inter
      ((isOpen_Ioo.preimage ((continuous_apply _).comp coords_cont)).inter
        (isOpen_Ioo.preimage ((continuous_apply _).comp coords_cont)))).measurableSet

end Ricci5.VolumeRead
