import Ricci5.KummerParametrixLinear

/-! # Measurability of chart changes integrated along a moving spatial slice -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

variable {I : Type*} {f g l : I → Field} {A : (I → Field) → I → Field}

variable {P₁ P₂ : I → Tower} {R : (I → Tower) → I → Field}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {φ ψ : Ω → I → Field}

variable {J : Type*} [Fintype J]

structure Kernel (Ω : Type*) [MeasurableSpace Ω] (I J : Type*) (T α : ℝ) where
  model : I → J → Term I T α
  row : Ω → I → J → Term I T α
  input : ∀ o i j, (row o i j).input = (model i j).input
  word : ∀ o i j, (row o i j).word = (model i j).word
  price : ∀ o i j δ, (row o i j).price δ ≤ (model i j).price δ
  timeless : ∀ o, Timeless (row o)
  coeff : ∀ i j z, Measurable (fun o => (row o i j).coeff z)
  change : ∀ i j z, Measurable (fun o => (row o i j).change z)

namespace Kernel
variable (q : Kernel Ω I J T α)

def integrate (μ : Measure Ω) (U : I → Tower) := average μ (fun o => matrix (q.row o) U)

omit [Fintype J] in
theorem meas_entry (r : Range T α δ B) (v : Prefix T α δ M P₁)
    (i : I) (j : J) (p : z ∈ slab T) :
    Measurable (fun o => (q.row o i j).apply P₁ z) := by
  classical
  let b := q.model i j
  let G := P₁ b.input b.word
  have c : ContinuousOn G (slab T) := (Prefix.oscillation r v (right_mem_Icc.mpr r.start)
    b.input b.order b.spatial).cont r.frac.pos
  have m : Measurable (extend T G) :=
    c.measurable_piecewise (g:=fun _ => 0) continuous_const.continuousOn (slab_meas T)
  convert (q.coeff i j z).mul (m.comp (q.change i j z)) using 1
  funext o
  simp only [Pi.mul_apply,Function.comp_apply,Term.apply,q.input,q.word]
  by_cases a : (q.row o i j).coeff z = 0
  · simp [a]
  rw [ext_eq _ ((q.row o i j).trans.maps z p a)]

theorem meas (r : Range T α δ B) (v : Prefix T α δ M P₁) :
    Meas (fun o => matrix (q.row o) P₁) := by
  intro i z
  by_cases a : z ∈ slab T
  · simp only [matrix,localize,ext_eq _ a,run]
    exact Finset.measurable_fun_sum _ (fun j _ => q.meas_entry r v i j a)
  simp only [matrix,localize,ext_out _ a]
  exact measurable_const

theorem coupling (μ : Measure Ω) [IsFiniteMeasure μ] (r : Range T α δ B)
    (p : ∀ i, ∑ j, (q.model i j).price δ ≤ C) (c : 0 ≤ C) :
    Coupling T α δ B (2*C*μ.real univ) (q.integrate μ) :=
  Coupling.integral μ r (fun o => Coupling.localRows r (q.timeless o) (fun i =>
    (Finset.sum_le_sum fun j _ => q.price o i j δ).trans (p i)) c) (by positivity)
    (fun v => q.meas r v)

end Kernel

end Ricci5.Parametrix
