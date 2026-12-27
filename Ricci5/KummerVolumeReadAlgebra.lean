import Ricci5.KummerVolumeReadSecond

/-! # Additivity and integrability for cut tests including the Lichnerowicz operator -/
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

def Admissible (b : ℝ) (Q : Space4 → Mat4) :=
  ∀ w₀, Integrable (value (Profile.first w₀) b Q) fixed

theorem admissible (h : 0 < a) :
    Admissible (a^2) Q ↔ ALE.Testable a (localizeMat (a^2) (ExactCut.mask (opening (a^2))) Q) := by
  rw [testable h,Admissible]
  apply forall_congr'
  intro w₀
  rw [funext (value_first _ _ _)]

theorem Paid.admits (h : Paid b Q D) : Admissible b Q := fun _ => major h _

theorem value_sub (L : Profile) (b : ℝ) (Q T : Space4 → Mat4) (y : EulerShell) :
    value L b (Q-T) y = value L b Q y - value L b T y := by
  simp only [value,entry,adapt,Pi.sub_apply,ALE.inBasis_sub,Matrix.sub_apply,
    mul_sub,Finset.sum_sub_distrib]

theorem Admissible.sub (q : Admissible b Q) (p : Admissible b T) : Admissible b (Q-T) := by
  intro w₀
  have e := (q w₀).sub (p w₀)
  exact e.congr (ae_of_all _ fun _ => (value_sub _ _ _ _ _).symm)

theorem Admissible.minus (q : Admissible b Q) (p : Admissible b T) (w₀ : Spin) :
    pull (Profile.first w₀) b (Q-T) =
      pull (Profile.first w₀) b Q - pull (Profile.first w₀) b T := by
  simp only [pull,value_sub,integral_sub (q w₀) (p w₀)]

open Kummer.Residual
variable {I : Type*} [Fintype I]

theorem linear_int (ha : 0 < a) (q : Deck a Q) (ξ : Frame Space4 I) :
    Admissible (a^2) (linear ξ (a^2) Q) := by
  rw [admissible ha]
  intro w₀
  have h := (transfer ha q.1.some (ExactCut.mask_smooth (opening (a^2)))
    (fun _ t => ExactCut.outer (opening_pos (sq_pos_of_pos ha)) t) w₀).1
  apply h.congr
  filter_upwards [ae_box ha] with y m
  have p := coords_chart m
  have k : rad (a^2) (fromEuler a (coords y) 0) = y.1 := ALE.to_from_rad ha p.1
  rw [test_frame ha p]
  have u (T : Space4 → Mat4) (l : ℝ → ℝ) :
      frame a (localizeMat (a^2) l T) (coords y) = l y.1 • frame a T (coords y) := by
    simp only [frame,Function.comp_apply,adapt,localizeMat,k,ALE.inBasis_smul]
  rw [u,match_frame ha p (q.2 _ (ALE.from_mem ha p)),contract_flip,scale_contract,contract_flip]
  rfl

end Ricci5.VolumeRead
