import Ricci5.KummerFoliationMaterial

/-! # Radial chart coefficients for independent axial and time paths -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Foliation

open Kummer.Residual EguchiHanson
open Spatial (form unit raw rawMode raiseRaw)
open ALE (Spin)
variable {H P : Space Space4 → Form Space4} {W : Space Space4 → Space4}
  {t u b : ℝ} {x y z : Space4} {p : Space Space4} {i j k : Fin 4}
  {V : ℝ → Spin} {B : ℝ → ℝ} {I : Type*} [Fintype I] {f : Frame Space4 I}

def base (B : ℝ → ℝ) (p : Space Space4) := raw (B p.1) p.2
def motion (B : ℝ → ℝ) (V : ℝ → Spin) (p : Space Space4) := ALE.beta (B p.1) (V p.1) p.2
def inverse (B : ℝ → ℝ) (p : Space Space4) := raiseRaw (B p.1) p.2

theorem base_entries (B : ℝ → ℝ) : entries (base B) = fun r => ALE.sym (B r) := by
  funext t y
  exact recover_mat _

theorem motion_leaf (B : ℝ → ℝ) (V : ℝ → Spin) (r : ℝ) :
    leaf (motion B V) r = ALE.beta (B r) (V r) := rfl

theorem coframe_smooth (d : ContDiffAt ℝ 2 B p.1) (h : 0 < B p.1) :
    ∀ i j, ContDiffAt ℝ 2 (fun z : Space Space4 => ALE.E (B z.1) z.2 i j) p := by
  have c : ContDiffAt ℝ 2 (fun z : Space Space4 => B z.1) p := d.comp p contDiffAt_fst
  have u (i j : Fin 4) :
      ContDiffAt ℝ 2 (fun z : Space Space4 => ALE.E (B z.1) z.2 i j) p := by
    simp only [ALE.E_entry]
    have u₁ : ContDiffAt ℝ 2 (fun z : Space Space4 => ALE.forms z.2 i j) p :=
      ((ALE.forms_smooth i j).contDiffAt.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp p contDiffAt_snd
    apply ContDiffAt.mul _ u₁
    fin_cases i <;> simp [ALE.weight,ALE.rad] <;> fun_prop (disch := positivity)
  exact u

theorem base_smooth (d : ContDiffAt ℝ 2 B p.1) (h : 0 < B p.1) :
    ContDiffAt ℝ 2 (base B) p := by
  have u := coframe_smooth (p:=p) d h
  change ContDiffAt ℝ 2 (form ∘ (fun z : Space Space4 => ALE.sym (B z.1) z.2)) p
  apply Spatial.smooth
  intro i j
  simp only [ALE.sym,Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffAt.sum fun k _ => (u k i).mul (u k j)

theorem motion_smooth (d : ContDiffAt ℝ 2 B p.1) (h : 0 < B p.1)
    (q : ContDiffAt ℝ 2 V p.1) (y : p.2 ∈ chart 0) :
    ContDiffAt ℝ 2 (motion B V) p := by
  have e := (Real.sin_pos_of_mem_Ioo y.2).ne'
  have c : ContDiffAt ℝ 2 (fun z : Space Space4 => B z.1) p := d.comp p contDiffAt_fst
  have g : ContDiffAt ℝ 2 (fun z : Space Space4 => V z.1) p := q.comp p contDiffAt_fst
  unfold motion ALE.beta
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [ALE.rates,ALE.turn,ALE.rad_sq] <;>
    fun_prop (disch := first | assumption | positivity)

end Ricci5.Foliation
