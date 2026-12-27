import Ricci5.KummerParametrixUnique

/-! # Averaging source terms in the weighted parabolic space -/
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

def Meas (φ : Ω → I → Field) := ∀ i z, Measurable (fun x => φ x i z)

def average (μ : Measure Ω) (φ : Ω → I → Field) (i : I) (z : Y) :=
  ∫ x, φ x i z ∂μ

theorem Meas.integrable (q : Meas φ) (h : ∀ x, Source T α M (φ x)) (i : I) (z : Y) :
    Integrable (fun x => φ x i z) μ :=
  (integrable_const M).mono' (q i z).aestronglyMeasurable (Eventually.of_forall fun x =>
    by rw [Real.norm_eq_abs]; exact ((h x).valid i).bound z)

theorem average_sub (m : Meas φ) (n : Meas ψ) (h : ∀ x, Source T α M (φ x))
    (k : ∀ x, Source T α N (ψ x)) :
    average μ φ - average μ ψ = average μ (φ-ψ) := by
  funext i z
  exact (integral_sub (m.integrable h i z) (n.integrable k i z)).symm

theorem average_bound {v : Ω → ℝ} (h : ∀ x, |v x| ≤ M) :
    |∫ x, v x ∂μ| ≤ M*μ.real univ := by
  have e := norm_integral_le_of_norm_le (μ:=μ) (f:=v) (integrable_const M)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)
  simpa only [Real.norm_eq_abs,integral_const,smul_eq_mul,mul_comm] using e

theorem Source.average (k : Fraction α) (b : 0 ≤ M) (h : ∀ x, Source T α M (φ x))
    (m : Meas φ) : Source T α (M*μ.real univ) (Parametrix.average μ φ) := by
  have l := mul_nonneg b (measureReal_nonneg (μ:=μ) (s:=univ))
  refine ⟨l,fun i => ⟨k,l,?_,?_,?_⟩⟩
  · intro z p
    simp [Parametrix.average,fun x => ((h x).valid i).off z p]
  · exact fun z _ => average_bound fun x => ((h x).valid i).bound z
  intro z p y a r d g
  unfold Parametrix.average
  rw [← integral_sub (m.integrable h i y) (m.integrable h i z)]
  exact (average_bound (μ:=μ) fun x => ((h x).valid i).osc p a d g).trans_eq (by ring)

theorem Meas.clip (m : Meas φ) (t : ℝ) : Meas (fun x => localize t (φ x)) := by
  intro i z
  by_cases h : z ∈ slab t
  · simpa only [localize,ext_eq _ h] using m i z
  simp only [localize,ext_out _ h]
  exact measurable_const

theorem clip_average (μ : Measure Ω) (φ : Ω → I → Field) (t : ℝ) :
    localize t (average μ φ) = average μ (fun x => localize t (φ x)) := by
  funext i z
  by_cases h : z ∈ slab t
  · simp only [localize,average,ext_eq _ h]
  simp [localize,average,ext_out _ h]

theorem Graded.average (k : Fraction α) (b : 0 ≤ M) (h : ∀ x, Graded T α δ M (φ x))
    (m : Meas φ) : Graded T α δ (M*μ.real univ) (Parametrix.average μ φ) := by
  refine ⟨mul_nonneg b measureReal_nonneg,?_,fun t a => ?_⟩
  · rw [←mul_assoc]
    exact Source.average k (mul_nonneg (gain_pos _ _).le b) (fun x => (h x).full) m
  rw [clip_average,←mul_assoc]
  exact Source.average k (mul_nonneg (gain_pos _ _).le b) (fun x => (h x).earlier t a) (m.clip t)

end Ricci5.Parametrix
