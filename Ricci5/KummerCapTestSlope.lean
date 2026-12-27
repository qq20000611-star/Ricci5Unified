import Ricci5.KummerCapTestNormal

/-! # Exact derivative term for a localized transverse tensor current -/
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

theorem localize (ha : 0 < a) (m : x ∈ chart a) (h : HasDerivAt u d (x 0)) (p : VD U x) :
    divergence a (times (radial u) U) x =
      u (x 0) * divergence a U x + d * speed a (x 0) * U x 0 := by
  have e (i : Fin 4) : dir a i (radial u) x =
      (Pi.single 0 (d * speed a (x 0)) : Space4) i := by
    have r : dir a i (fun z : Space4 => z 0) x = frameDirection a x i 0 := by
      rw [dir,(hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : Fin 4 => ℝ) 0 x).fderiv]
      rfl
    rw [frameDirection_radial ha m] at r
    have w : dir a i (radial u) x = d * dir a i (fun z : Space4 => z 0) x := by
      rw [dir,show radial u = u ∘ fun z : Space4 => z 0 from rfl,
        (h.comp_hasFDerivAt x (differentiableAt_apply (𝕜:=ℝ) (0:Fin 4) x).hasFDerivAt).fderiv]
      rfl
    rw [w,r]
    by_cases j : i = 0
    · simp [j,speed]
    simp [j,Ne.symm j]
  rw [← single_dotProduct (i:=(0:Fin 4)) (v:=U x)]
  simp only [divergence,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [vecNabla,times,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec_smul]
  rw [dir_mul _ i (radial_diff h) (p i),e]
  unfold radial
  ring

end Ricci5.CapTest
