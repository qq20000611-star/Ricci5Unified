import Ricci5.KummerB2Differentiate

/-! # Scale charts for the rough Laplacian

The variable `V` denotes the fixed space of smooth one-forms in the marking.
In coordinates of length `s`, the readings of a metric and a covector are
respectively `s⁻² φ* h` and `s⁻¹ φ* u`. The operator on the left is the
coordinate rough Laplacian, including its lower order coefficients. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω ι V Λ : Type*} [AddCommGroup V] [Module ℝ V]
variable {ν δ M N : ℝ}

structure Atlas (Ω ι V : Type*) [AddCommGroup V] [Module ℝ V] where
  R : ℝ
  pos : 0 < R
  s : Ω → ι → ℝ
  radius : ∀ w i, 0 < s w i
  read : Ω → ι → V →ₗ[ℝ] (X → X)
  G : Ω → ι → X → Mx
  metric : ChartMetric R (fun t : Ω × ι => G t.1 t.2)
  op : Ω → V →ₗ[ℝ] V
  smooth : ∀ w i v j x, x ∈ ball (0:X) R →
    ContDiffAt ℝ ∞ (fun y => read w i v y j) x
  rough : ∀ w i v x, x ∈ ball (0:X) R →
    roughOne (G w i) (read w i v) x = (s w i)^2 • read w i (op w v) x

namespace Atlas
variable (A : Atlas Ω ι V)

/-- Weighted physical components. -/
def W (δ : ℝ) (w : Ω) (i : ι) := (A.s w i)^δ • A.read w i

def fields (δ : ℝ) (τ : Λ → Ω) (v : Λ → V) (t : Λ × ι) : X → X :=
  A.W δ (τ t.1) t.2 (v t.1)

def metrics (τ : Λ → Ω) (t : Λ × ι) := A.G (τ t.1) t.2

theorem charts (τ : Λ → Ω) : ChartMetric A.R (A.metrics τ) :=
  A.metric.comp (fun t : Λ × ι => (τ t.1,t.2))

theorem regular (δ : ℝ) (τ : Λ → Ω) (v : Λ → V) :
    Regular A.R (A.fields δ τ v) :=
  fun j t x hx => contDiffAt_const.mul (A.smooth (τ t.1) t.2 (v t.1) j x hx)

theorem equation (ν : ℝ) (τ : Λ → Ω) (v : Λ → V) :
    Satisfies A.R (A.metrics τ) (A.fields ν τ v)
      (A.fields (ν+2) τ (fun l => A.op (τ l) (v l))) := by
  have h : Satisfies A.R (A.metrics τ) (fun t => A.read (τ t.1) t.2 (v t.1))
      (fun t => A.s (τ t.1) t.2 ^ 2 • A.read (τ t.1) t.2 (A.op (τ t.1) (v t.1))) :=
    fun t x hx => A.rough _ _ _ x hx
  have k := h.scale (A.charts τ)
    (fun j t x hx => A.smooth (τ t.1) t.2 (v t.1) j x hx) (fun t => A.s (τ t.1) t.2 ^ ν)
  intro t x hx
  refine (k t x hx).trans ?_
  simp only [fields,W,LinearMap.smul_apply,Pi.smul_apply,smul_smul,
    Real.rpow_add (A.radius _ _),Real.rpow_two]

/-- A single fixed Hölder exponent suffices for the zeroth order estimate. -/
structure Test (δ : ℝ) (w : Ω) (v : V) (C : ℝ) : Prop where
  nn : 0 ≤ C
  bound : ∀ j, OnCube (A.R/2) half (fun i x => A.W δ w i v x j) C

variable {A} {w : Ω} {v : V}
theorem Test.mono (h : A.Test δ w v M) (le : M ≤ N) : A.Test δ w v N :=
  ⟨h.nn.trans le,fun j => (h.bound j).mono le⟩

theorem Test.scale (h : A.Test δ w v M) (t : ℝ) (ht : 0 ≤ t) :
    A.Test δ w (t • v) (t*M) := by
  refine ⟨mul_nonneg ht h.nn,fun j => ⟨mul_nonneg ht h.nn,?_,?_⟩⟩
  · intro i x hx
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left ((h.bound j).value i x hx) ht
  intro i x hx y hy
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_nonneg ht,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.bound j).osc i x hx y hy) ht

theorem test_zero (A : Atlas Ω ι V) (δ : ℝ) (w : Ω) : A.Test δ w 0 0 := by
  refine ⟨le_rfl,fun j => ⟨le_rfl,?_,?_⟩⟩ <;> simp

theorem tests {τ : Λ → Ω} {v : Λ → V} (h : Controlled A.R (A.fields δ τ v)) :
    ∃ C ≥ 0, ∀ l, A.Test δ (τ l) (v l) C := by
  obtain ⟨C,c,b⟩ := Bounded.finite (fun j => (h j 0).basic)
    (r := A.R/2) ⟨half_pos A.pos,half_lt_self A.pos⟩
  exact ⟨C,c,fun l => ⟨c,fun j => ⟨c,fun i => (b j).value (l,i),
    fun i => (b j).osc (l,i)⟩⟩⟩

end Atlas
end Ricci5.Kummer.AxialGauge
