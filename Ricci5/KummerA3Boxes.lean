import Ricci5.KummerA3Material
import Ricci5.KummerA3Dyadic

/-! # From shell estimates to the multiplier norm on the entire strip -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

open Ricci5.CapMoments MeasureTheory Ricci5.PeriodMoments
variable {U E : Type*} [MeasurableSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α σ K ε geo F W : ℝ} {S : Set AxialPoint} {f : AxialPoint → ℝ}
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {p : Problem X Y Z} {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The scale and amplitude are frozen at the centre of each box. -/
structure Box where
  domain : Set AxialPoint
  a : ℝ
  L : ℝ
  R : ℝ
  A : ℝ
  pos : 0 < a
  regular : a ≤ L
  inside : a ≤ R
  amplitude : 0 < A
  time : ℝ
  axis : ℝ

namespace Box
variable (b : Box)
def t (x : AxialPoint) := b.time + b.a^2*x.t
def z (x : AxialPoint) := b.axis + b.a*x.z
def normalized (m : Material p ι H) (i : ι) (v : Z) (x : AxialPoint) :=
  b.a^2/b.A * m.row i (b.t x) (b.z x) v

end Box

/-- The fields in a row are the summands of the five integrals in the
identity obtained by differentiating the material constraint. The row
bound itself is not part of the data. -/
structure Boxes (m : Material p ι H) (U E : Type*) [MeasurableSpace U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (α σ K geo : ℝ) where
  charts : Set Box
  norm : ∀ v B, 0 ≤ B →
    (∀ b ∈ charts, ∀ i, BoxBound b.domain α (b.normalized m i v) B) → ‖v‖ ≤ K*B
  row : ∀ b ∈ charts, ∀ i f w, Row U E b.domain α σ K ‖f‖ ‖w‖
    (b.normalized m i (p.C f + p.N w))
  slow : ∀ b h i f w, (row b h i f w).scale.slow = b.a/b.L
  edge : ∀ b h i f w, (row b h i f w).scale.edge = b.a/b.R
  defect : ∀ b h i f w, (row b h i f w).scale.geo ≤ geo
  gram : ‖p.G.symm.toContinuousLinearMap‖ ≤ K

def constant (K σ : ℝ) := K*(K*cost K σ)

theorem constant_nn (hk : 0 ≤ K) (hs : 0 < σ) : 0 ≤ constant K σ :=
  mul_nonneg hk (mul_nonneg hk (cost_nn _ hk hs))

theorem Boxes.estimate {m : Material p ι H} (b : Boxes m U E α σ K geo)
    (budget : ∀ r ∈ b.charts, r.a/r.L + (r.a/r.R)^(σ+2) + geo ≤ ε)
    (hs : 0 < σ) (hk : 0 ≤ K) (he : 0 ≤ ε)
    {f : Y} {w : X} {v : Z} (h : p.Solution f w v) :
    ‖v‖ ≤ constant K σ * (‖f‖ + ε*‖w‖) := by
  have z := b.norm (p.C f + p.N w) (cost K σ * (‖f‖ + ε*‖w‖))
    (mul_nonneg (cost_nn _ hk hs) (by positivity))
    (fun r hr i => (b.row r hr i f w).bound (by
      rw [b.slow,b.edge]
      exact (add_le_add le_rfl (b.defect r hr i f w)).trans (budget r hr))
      hs hk (norm_nonneg _) (norm_nonneg _))
  rw [(p.multiplier h.1).mp h.2,Problem.response,norm_neg,constant,mul_assoc K,mul_assoc K]
  exact (p.G.symm.toContinuousLinearMap.le_of_opNorm_le b.gram _).trans
    (mul_le_mul_of_nonneg_left z hk)
end Ricci5.Kummer.MovingCap
