import Ricci5.KummerParametrixIntegral

/-! # Addition and weighted estimates for local and nonlocal perturbations -/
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

structure Coupling (T α δ B C : ℝ) (R : (I → Tower) → I → Field) : Prop where
  interval : Range T α δ B
  nn : 0 ≤ C
  maps : ∀ {M P₁}, Prefix T α δ M P₁ → Graded T α δ (C*M) (R P₁)
  diff : ∀ {M N P₁ P₂}, Prefix T α δ M P₁ → Prefix T α δ N P₂ →
    R P₁ - R P₂ = R (P₁-P₂)

def Satisfies (T : ℝ) (R : (I → Tower) → I → Field) (f : I → Field) (U : I → Tower) :=
  ∀ i, ∀ z ∈ slab T, P (U i) z = f i z + R U i z

namespace Coupling
variable {S : (I → Tower) → I → Field} {D : ℝ}

theorem add (h : Coupling T α δ B C R) (q : Coupling T α δ B D S) :
    Coupling T α δ B (C+D) (R+S) := by
  refine ⟨h.interval,add_nonneg h.nn q.nn,?_,?_⟩
  · intro M U u
    rw [Pi.add_apply,add_mul]
    exact (h.maps u).add (q.maps u)
  intro M N U V u v
  simp only [Pi.add_apply,add_sub_add_comm,h.diff u v,q.diff u v]

theorem localRows {J : Type*} [Fintype J] {a : I → J → Term I T α}
    (h : Range T α δ B) (e : Timeless a)
    (l : ∀ i, ∑ j, (a i j).price δ ≤ C) (k : 0 ≤ C) :
    Coupling T α δ B (2*C) (matrix a) :=
  ⟨h,by positivity,fun v => graded_matrix h v e l k,fun _ _ => matrix_sub _ _ _⟩

theorem integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A : Ω → (I → Tower) → I → Field} (h : Range T α δ B)
    (q : ∀ o, Coupling T α δ B C (A o)) (b : 0 ≤ C)
    (m : ∀ {M U}, Prefix T α δ M U → Meas (fun o => A o U)) :
    Coupling T α δ B (C*μ.real univ) (fun U => average μ (fun o => A o U)) := by
  refine ⟨h,mul_nonneg b measureReal_nonneg,?_,?_⟩
  · intro M U u
    rw [mul_right_comm]
    exact Graded.average h.frac (mul_nonneg b u.1) (fun x => (q x).maps u) (m u)
  intro M N U V u v
  rw [average_sub (m u) (m v) (fun x => ((q x).maps u).full) (fun x => ((q x).maps v).full)]
  congr 1
  exact funext fun o => (q o).diff u v

end Coupling

end Ricci5.Parametrix
