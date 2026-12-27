import Ricci5.KummerVolumeReadPrice

/-! # Scale-uniform bounds for any number of differentiated profiles -/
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

def Bounded (b : ℝ) (Q : Space4 → Mat4) (D : ℝ) :=
  ∀ x ∈ ALE.box, rad b (x 0) ≤ 4*opening b → ∀ i j, |adapt b Q x i j| ≤ D / rad b (x 0)

theorem cap (L : Profile) :
    ∃ M > (0:ℝ), ∀ {b D : ℝ} {Q : Space4 → Mat4}, 0 < b → 0 ≤ D → Bounded b Q D →
      ∀ y : EulerShell, coords y ∈ ALE.box → |value L b Q y| ≤ M * D * price b y := by
  obtain ⟨N,k,l⟩ := L.bounded
  refine ⟨16*N,by positivity,?_⟩
  intro b D Q h e g y p
  have r := ALE.rad_pos h y.1
  have o := opening_pos h
  have z (i j : Fin 4) : |entry L b Q (coords y) i j| ≤ N * D * price b y := by
    by_cases v : rad b (coords y 0) ≤ 4*opening b
    · rw [entry,abs_mul,abs_mul]
      have m := g _ p v i j
      have w := l i j b y.1 h
      change |amp b y.1| * |L.coeff i j (args b y.1)| * _ ≤ _
      refine (mul_le_mul (mul_le_mul_of_nonneg_left w (abs_nonneg _)) m
        (abs_nonneg _) (by positivity)).trans ?_
      rw [amp,abs_of_pos (by positivity),price,show coords y 0 = y.1 from rfl]
      field_simp
      exact le_rfl
    have q : 8 < (args b (coords y 0)).1 :=
      (lt_div_iff₀ o).mpr (by linarith)
    rw [entry,L.off _ _ _ q,mul_zero,zero_mul,abs_zero]
    exact mul_nonneg (by positivity) (price_pos h _).le
  unfold value
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => z i j)) ?_
  simp
  linarith

end Ricci5.VolumeRead
