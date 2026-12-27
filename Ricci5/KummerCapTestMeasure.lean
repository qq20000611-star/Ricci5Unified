import Ricci5.KummerCapTestBound
import Ricci5.KummerSpatialEinstein
import Ricci5.KummerALEMultiplier

/-! # Bridge from the Euler volume pairing to the fixed radial coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.CapTest

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open Kato Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

def adapt (b : ℝ) (Q : Space4 → Mat4) (x : Space4) := inBasis (ALE.E b x)⁻¹ (Q x)
def frame (a : ℝ) (Q : Space4 → Mat4) := adapt (a^2) Q ∘ fromEuler a

theorem composite (A B C : Mat4) :
    inBasis A (inBasis B C) = inBasis (B*A) C := by
  simp only [inBasis,transpose_mul,Matrix.mul_assoc]

theorem recover (hb : 0 < b) (hx : x ∈ chart 0) (Q : Space4 → Mat4) :
    inBasis (ALE.E b x) (adapt b Q x) = Q x := by
  rw [adapt,composite,Matrix.nonsing_inv_mul _ (ALE.E_invert hb hx)]
  simp [inBasis]

theorem test_frame (ha : 0 < a) (m : x ∈ chart a) (Q : Space4 → Mat4) (w₀ : Spin) :
    ALE.test a w₀ Q x = contract (tensorMode a w₀ x) (frame a Q x) := by
  have k := ALE.from_mem ha m
  have z := ALE.pair_basis (ALE.E_invert (sq_pos_of_pos ha) k)
    (ALE.mode (a^2) w₀ (fromEuler a x)) (adapt (a^2) Q (fromEuler a x))
  rw [recover (sq_pos_of_pos ha) k] at z
  refine z.trans ?_
  simp only [ALE.mode,ALE.amp,show fromEuler a x 0 = discRoot a (x 0) from rfl,
    ALE.to_from_rad ha m.1,ALE.tensor_eq,tensorMode,modeAmplitude,frame,
    Function.comp_apply,contract,colDot]
  exact Finset.sum_comm

def localizeMat (b : ℝ) (u : ℝ → ℝ) (Q : Space4 → Mat4) (x : Space4) :=
  u (ALE.rad b (x 0)) • Q x

theorem moment (ha : 0 < a) (Q : Space4 → Mat4) (w₀ : Spin) (u : ℝ → ℝ) :
    ALE.moment a w₀ (localizeMat (a^2) u Q) = mass a u w₀ (frame a Q) := by
  apply integral_congr_ae
  filter_upwards [ae_box ha] with y m
  have p := coords_chart m
  have k : ALE.rad (a^2) (fromEuler a (coords y) 0) = y.1 := ALE.to_from_rad ha p.1
  rw [test_frame ha p,tested]
  simp only [frame,Function.comp_apply,adapt,localizeMat,k,ALE.inBasis_smul]
  rw [contract_flip,scale_contract,contract_flip]

end Ricci5.CapTest
