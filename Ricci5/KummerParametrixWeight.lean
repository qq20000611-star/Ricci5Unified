import Ricci5.KummerParametrixThreshold

/-! # Exponentially graded source norms on all prefix intervals -/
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

def gain (δ t : ℝ) := Real.exp (t / δ^3)
theorem gain_pos (δ t : ℝ) : 0 < gain δ t := Real.exp_pos _

theorem gain_one (h : 0 < δ) (p : 0 ≤ t) : 1 ≤ gain δ t :=
  Real.one_le_exp (by positivity)

theorem gain_delay (h : 0 < δ) (t : ℝ) : gain δ (t-δ^2) ≤ gain δ t * δ := by
  rw [gain,gain,sub_div,show δ^2/δ^3=1/δ by field_simp,Real.exp_sub]
  have g : 1/δ ≤ Real.exp (1/δ) := by linarith only [Real.add_one_le_exp (1/δ)]
  apply div_le_iff₀ (Real.exp_pos _)|>.mpr
  rw [mul_assoc]
  exact le_mul_of_one_le_right (Real.exp_pos _).le ((div_le_iff₀' h).mp g)

theorem clip_sub (t : ℝ) (f g : I → Field) :
    localize t (f-g) = localize t f - localize t g := by
  funext i z
  by_cases x : z ∈ slab t
  · simp [localize,ext_eq _ x]
  simp [localize,ext_out _ x]

theorem clip_add (t : ℝ) (f g : I → Field) :
    localize t (f+g) = localize t f + localize t g := by
  funext i z
  by_cases x : z ∈ slab t
  · simp [localize,ext_eq _ x]
  simp [localize,ext_out _ x]

theorem clip_zero (t : ℝ) : localize t (0:I → Field) = 0 := by
  funext i z
  by_cases x : z ∈ slab t
  · simp [localize,ext_eq _ x]
  simp [localize,ext_out _ x]

theorem Source.restrict (h : Source T α M f) (e : t ≤ T) :
    Source t α M (localize t f) :=
  ⟨h.nn,fun i => extend_rough (h.valid i).frac h.nn
    ((h.valid i).sup.restrict (fun _ x => ⟨x.1,x.2.trans e⟩))
    ((h.valid i).osc.restrict (fun _ x => ⟨x.1,x.2.trans e⟩))⟩

structure Graded (T α δ M : ℝ) (f : I → Field) : Prop where
  nn : 0 ≤ M
  full : Source T α (gain δ T*M) f
  earlier : ∀ t ∈ Icc 0 T, Source t α (gain δ t*M) (localize t f)

theorem Source.graded (h : Source T α M f) (d : 0 < δ) (p : 0 ≤ T) :
    Graded T α δ M f :=
  ⟨h.nn,h.mono (le_mul_of_one_le_left h.nn (gain_one d p)),fun _ l =>
    (h.restrict l.2).mono (le_mul_of_one_le_left h.nn (gain_one d l.1))⟩

namespace Graded

theorem add (a : Graded T α δ M f) (b : Graded T α δ N g) :
    Graded T α δ (M+N) (f+g) := by
  refine ⟨add_nonneg a.nn b.nn,by rw [mul_add]; exact a.full.add b.full,?_⟩
  intro t e
  rw [clip_add,mul_add]
  exact (a.earlier _ e).add (b.earlier _ e)

theorem sub (a : Graded T α δ M f) (b : Graded T α δ N g) :
    Graded T α δ (M+N) (f-g) := by
  refine ⟨add_nonneg a.nn b.nn,by rw [mul_add]; exact a.full.sub b.full,?_⟩
  intro t e
  rw [clip_sub,mul_add]
  exact (a.earlier _ e).sub (b.earlier _ e)

theorem mono (a : Graded T α δ M f) (l : M ≤ N) : Graded T α δ N f :=
  ⟨a.nn.trans l,a.full.mono (mul_le_mul_of_nonneg_left l (gain_pos _ _).le),fun _ e =>
    (a.earlier _ e).mono (mul_le_mul_of_nonneg_left l (gain_pos _ _).le)⟩

theorem zero (T δ : ℝ) (k : Fraction α) : Graded T α δ 0 (0:I → Field) :=
  ⟨le_refl _,by rw [mul_zero]; exact Source.zero T k,fun t _ =>
    by rw [mul_zero,clip_zero]; exact Source.zero t k⟩

end Graded

end Ricci5.Parametrix
