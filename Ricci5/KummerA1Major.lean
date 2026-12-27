import Ricci5.KummerA1Finite

/-! # Uniform estimates relative to a pointwise majorant -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {D : Set Y} {F G H₀ q r : Scalar} {a b : ℝ}


def Major (D : Set Y) (q F : Scalar) := ∃ C, 0 < C ∧ ∀ z ∈ D, |F z| ≤ C*q z

theorem Major.of {C : ℝ} (c : 0 ≤ C) (b : ∀ z ∈ D, |F z| ≤ C * q z)
    (n : ∀ z ∈ D, 0 ≤ q z) : Major D q F :=
  ⟨C+1,by linarith,fun z h => (b z h).trans
    (mul_le_mul_of_nonneg_right (by linarith) (n z h))⟩

theorem Major.congr (f : Major D q F) (e : EqOn F G D) : Major D q G := by
  obtain ⟨C,c,h⟩ := f
  exact ⟨C,c,fun z p => by rw [←e p]; exact h z p⟩

theorem Major.smul (f : Major D q F) (a : ℝ) : Major D q (fun z => a * F z) := by
  obtain ⟨C,c,h⟩ := f
  refine ⟨(|a|+1)*C,by positivity,fun z p => ?_⟩
  rw [abs_mul,mul_assoc]
  have := abs_nonneg (F z)
  exact mul_le_mul (by linarith) (h z p) this (by positivity)

theorem Major.add (f : Major D q F) (g : Major D q G) : Major D q (F+G) := by
  obtain ⟨C,c,h⟩ := f
  obtain ⟨L,l,m⟩ := g
  refine ⟨C+L,by positivity,fun z p => ?_⟩
  rw [add_mul]; exact (abs_add_le _ _).trans (add_le_add (h z p) (m z p))

theorem Major.sub (f : Major D q F) (g : Major D q G) : Major D q (F-G) := by
  obtain ⟨C,c,h⟩ := f
  obtain ⟨L,l,m⟩ := g
  refine ⟨C+L,by positivity,fun z p => ?_⟩
  rw [add_mul]; exact (abs_sub _ _).trans (add_le_add (h z p) (m z p))

theorem Major.mul (f : Major D q F) (g : Major D r G) : Major D (q*r) (F*G) := by
  obtain ⟨C,c,h⟩ := f
  obtain ⟨L,l,m⟩ := g
  refine ⟨C*L,by positivity,fun z p => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul,mul_mul_mul_comm]
  exact mul_le_mul (h z p) (m z p) (abs_nonneg _) ((abs_nonneg _).trans (h z p))

theorem Major.family {ι : Type*} [Finite ι] {A : ι → Scalar}
    (n : ∀ z ∈ D, 0 ≤ q z) (f : ∀ i, Major D q (A i)) :
    ∃ C, 0 < C ∧ ∀ i z, z ∈ D → |A i z| ≤ C * q z :=
  finite_constant (p:=fun i C => ∀ z ∈ D, |A i z| ≤ C * q z)
    (fun _ _ _ h p z e => (h z e).trans (mul_le_mul_of_nonneg_right p (n z e)))
    (fun i => (f i).imp fun _ j => j.2)

end Ricci5.Kummer.AxisChart
