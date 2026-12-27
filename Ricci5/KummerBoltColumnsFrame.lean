import Ricci5.KummerB4Frame
import Ricci5.EguchiHansonMetricShells
import Ricci5.EguchiHansonAdaptedInner

/-! # Inverting the adapted quaternion frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltColumns

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open scoped Quaternion RealInnerProductSpace
open Matrix
open scoped Matrix.Norms.Elementwise
variable {ψ r : ℝ} {x y : Space4} {z : EulerShell} {v : OpenChart} {A : Mat4}

def read (A : Mat4) : Columns :=
  WithLp.toLp 2 (fun j => ∑ i, A i j • frame i)

theorem entries_read (A : Mat4) : entries (read A) = A := by
  ext i j
  change ⟪∑ k, A k j • frame k,frame i⟫ = A i j
  simp [sum_inner,real_inner_smul_left,frame_inner]

def pack (ψ : ℝ) : Mat4 →L[ℝ] Columns := Kummer.Residual.bundle
  (fun A => read (transition ψ * A * transition ψ))
  (by
    intro A B
    rw [Matrix.mul_add,Matrix.add_mul]
    apply PiLp.ext
    intro j
    change ∑ i, (transition ψ * A * transition ψ + transition ψ * B * transition ψ) i j • frame i = ∑ i, (transition ψ * A * transition ψ) i j • frame i + ∑ i, (transition ψ * B * transition ψ) i j • frame i
    simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib])
  (by
    intro t A
    rw [Matrix.mul_smul,Matrix.smul_mul]
    apply PiLp.ext
    intro j
    change ∑ i, (t • (transition ψ * A * transition ψ)) i j • frame i = t • ∑ i, (transition ψ * A * transition ψ) i j • frame i
    simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum])

theorem unpack (ψ : ℝ) (A : Mat4) : adaptedEntries ψ (pack ψ A) = A := by
  change transition ψ * entries (read (transition ψ * A * transition ψ)) * (transition ψ)ᵀ = _
  rw [entries_read,transition_symm,←Matrix.mul_assoc,←Matrix.mul_assoc,transition_square,
    Matrix.one_mul,Matrix.mul_assoc,transition_square,Matrix.mul_one]

end Ricci5.BoltColumns
