import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! Classical coordinate definitions on a real five-dimensional atlas. All spatial
derivatives below are Fréchet derivatives of coordinate functions on chart targets. -/

noncomputable section
open Set Matrix Manifold
open scoped ContDiff BigOperators
namespace Ricci5

abbrev Index5 := Fin 5
abbrev Space5 := Index5 → ℝ
abbrev MetricMatrix := Matrix Index5 Index5 ℝ

namespace LocalMetric

section CoordinateTensor
variable {d : ℕ} (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)

def partialDeriv (f : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

@[simp] theorem partialDeriv_const (c : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv (fun _ => c) i x = 0 := by
  exact congrArg (fun A : (Fin d → ℝ) →L[ℝ] ℝ => A (Pi.single i 1))
    (hasFDerivAt_const c x (𝕜 := ℝ)).fderiv

/-- Γᵏᵢⱼ in a fixed spatial chart. -/
def christoffel (x : Fin d → ℝ) (k i j : Fin d) : ℝ :=
  (1/2 : ℝ) * ∑ l, (g x)⁻¹ k l *
    (partialDeriv (fun y => g y j l) i x + partialDeriv (fun y => g y i l) j x -
     partialDeriv (fun y => g y i j) l x)

/-- The l-th component of R(∂ᵢ,∂ⱼ)∂ₖ, with the convention giving positive Ricci on spheres. -/
def riemann (x : Fin d → ℝ) (l k i j : Fin d) : ℝ :=
  partialDeriv (fun y => christoffel g y l j k) i x -
  partialDeriv (fun y => christoffel g y l i k) j x +
  ∑ m, (christoffel g x m j k * christoffel g x l i m -
        christoffel g x m i k * christoffel g x l j m)

/-- Sectional curvature of two coordinate vectors when their Gram determinant is positive. -/
def coordinateSectional (x : Fin d → ℝ) (i j : Fin d) : ℝ :=
  (∑ l, g x i l * riemann g x l j i j) / (g x i i * g x j j - (g x i j)^2)

end CoordinateTensor

variable (g : Space5 → MetricMatrix)

def ricci (x : Space5) (k j : Index5) : ℝ := ∑ i, riemann g x i k i j

def scalar (x : Space5) : ℝ := ∑ i, ∑ j, (g x)⁻¹ i j * ricci g x i j

/-- The metric norm of a fully covariant tensor in these coordinates. -/
def covariantNorm (n : ℕ) (h : MetricMatrix) (A : (Fin n → Index5) → ℝ) : ℝ :=
  Real.sqrt (∑ I, ∑ J, (∏ k, h⁻¹ (I k) (J k)) * A I * A J)

def ricciNorm (x : Space5) : ℝ :=
  covariantNorm 2 (g x) (fun I => ricci g x (I 0) (I 1))

def riemannNorm (x : Space5) : ℝ :=
  covariantNorm 4 (g x) (fun I => ∑ l, g x (I 0) l * riemann g x l (I 1) (I 2) (I 3))

@[simp] theorem christoffel_constant (h : MetricMatrix) (x : Space5) (k i j : Index5) :
    christoffel (fun _ => h) x k i j = 0 := by
  unfold christoffel
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
  intro l _
  apply mul_eq_zero_of_right
  simp only [partialDeriv_const, add_zero, sub_self]

@[simp] theorem riemann_constant (h : MetricMatrix) (x : Space5) (l k i j : Index5) :
    riemann (fun _ => h) x l k i j = 0 := by
  simp [riemann, partialDeriv]

theorem scalar_constant (h : MetricMatrix) (x : Space5) : scalar (fun _ => h) x = 0 := by
  unfold scalar
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun k _ => riemann_constant h x k i k j))

end LocalMetric

/-- Coordinate changes between the preferred charts centered at p and q. -/
def chartChange {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X]
    (p q : X) (x : Space5) : Space5 := (chartAt Space5 q) ((chartAt Space5 p).symm x)

/-- A smooth unnormalized Ricci flow on a five-dimensional smooth manifold,
specified by compatible positive metric matrices in charts. At time zero the
time derivative is a right derivative. Total coordinate functions are only
constrained on their chart targets and for times in [0,T). -/
structure ChartRicciFlow (X : Type*) [TopologicalSpace X] [ChartedSpace Space5 X] (T : ℝ) where
  metric : X → ℝ → Space5 → MetricMatrix
  smooth : ∀ p i j, ContDiffOn ℝ ∞ (fun u : ℝ × Space5 => metric p u.1 u.2 i j)
    (Ico 0 T ×ˢ (chartAt Space5 p).target)
  positive : ∀ p t, t ∈ Ico 0 T → ∀ x ∈ (chartAt Space5 p).target, (metric p t x).PosDef
  overlap : ∀ p q t, t ∈ Ico 0 T → ∀ x : X,
    x ∈ (chartAt Space5 p).source → x ∈ (chartAt Space5 q).source → ∀ i j,
    metric p t (chartAt Space5 p x) i j =
      ∑ k, ∑ l,
        LocalMetric.partialDeriv (fun y => chartChange p q y k) i (chartAt Space5 p x) *
        metric q t (chartAt Space5 q x) k l *
        LocalMetric.partialDeriv (fun y => chartChange p q y l) j (chartAt Space5 p x)
  evolution : ∀ p t, t ∈ Ico 0 T → ∀ x ∈ (chartAt Space5 p).target, ∀ i j,
    HasDerivWithinAt (fun s => metric p s x i j) (-2 * LocalMetric.ricci (metric p t) x i j)
      (Ico 0 T) t

namespace ChartRicciFlow
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Space5 X] {T : ℝ}

def scalar (g : ChartRicciFlow X T) (t : ℝ) (x : X) : ℝ :=
  LocalMetric.scalar (g.metric x t) (chartAt Space5 x x)

def ricciNorm (g : ChartRicciFlow X T) (t : ℝ) (x : X) : ℝ :=
  LocalMetric.ricciNorm (g.metric x t) (chartAt Space5 x x)

def riemannNorm (g : ChartRicciFlow X T) (t : ℝ) (x : X) : ℝ :=
  LocalMetric.riemannNorm (g.metric x t) (chartAt Space5 x x)

def peak (g : ChartRicciFlow X T) (t : ℝ) : ℝ := sSup (range (g.riemannNorm t))
end ChartRicciFlow
end Ricci5
