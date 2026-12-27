import Ricci5.KummerA3Projection
import Ricci5.KummerA3Normalization
import Ricci5.KummerA3MultiplierSpace

/-! # Local mode charts on the core and the zero extension past the support -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {S : Type*} {V P Γ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [PseudoMetricSpace P] {α D K : ℝ} {G : Z →L[ℝ] Z}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Q W Δ : Type} [PseudoMetricSpace Q] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {a : Multiplier Z S V P Γ α} {M : Z →L[ℝ] Y}

/-- A nonzero output box has a projection to an axial chart, a bounded
    amplitude change and a matrix of modes. Input is pulled back from
    that chart, with zero input used off the support. -/
structure ModeAtlas (a : Multiplier Z S V P Γ α) (M : Z →L[ℝ] Y)
    (Q W Δ : Type) [PseudoMetricSpace Q] [NormedAddCommGroup W] [NormedSpace ℝ W] (D : ℝ) where
  domain : Δ → Set Q
  output : Δ → Y → Q → W
  active : Δ → Bool
  empty : ∀ i, active i = false → ∀ v, ∀ x ∈ domain i, output i (M v) x = 0
  γ : ∀ i, active i = true → Γ
  project : Δ → Q → P
  inside : ∀ i h, MapsTo (project i) (domain i) (a.domain (γ i h))
  J : ℝ
  jl : 1 ≤ J
  lip : ∀ i, active i = true → ∀ x ∈ domain i, ∀ y ∈ domain i,
    dist (project i x) (project i y) ≤ J * dist x y
  A : ℝ
  an : 0 ≤ A
  change : Δ → ℝ
  amplitude : ∀ i, active i = true → change i ∈ Icc (0:ℝ) A
  matrix : Δ → Q → V →L[ℝ] W
  mode : ∀ i, BoxBound (domain i) α (matrix i) D
  acts : ∀ i h v, ∀ x ∈ domain i, output i (M v) x = matrix i x
    ((change i * a.scale (γ i h)) • a.read v (a.point (γ i h) (project i x)))
  N : ℝ
  nn : 0 ≤ N
  norm : ∀ y B, 0 ≤ B → (∀ i, BoxBound (domain i) α (output i y) B) → ‖y‖ ≤ N*B

namespace ModeAtlas
variable (g : ModeAtlas a M Q W Δ D)

def cost := g.A * (g.J^α * a.L)

def input (i : Δ) (v : Z) (x : Q) : V :=
  if h : g.active i = true then
    (g.change i * a.scale (g.γ i h)) • a.read v (a.point (g.γ i h) (g.project i x))
  else 0

theorem cost_nn : 0 ≤ g.cost :=
  mul_nonneg g.an (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans g.jl) _) a.ln)

theorem rows (i : Δ) (v : Z) (x : Q) (hx : x ∈ g.domain i) :
    g.output i (M v) x = g.matrix i x (g.input i v x) := by
  unfold input
  split
  · exact g.acts i _ v x hx
  next h =>
    rw [g.empty i (by simpa using h) v x hx,map_zero]

end ModeAtlas

end Ricci5.Kummer.MovingCap
