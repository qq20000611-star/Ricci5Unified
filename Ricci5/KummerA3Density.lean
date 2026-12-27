import Ricci5.KummerA3Powers

/-! # The physical density assumptions in the undifferentiated variables -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory Ricci5.PeriodMoments
open scoped RealInnerProductSpace
variable {U E : Type*} [MeasurableSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α σ K F W : ℝ} {b : Box} {S : Set AxialPoint} {f : AxialPoint → ℝ}
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {p : Problem X Y Z} {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {m : Material p ι H} {i : ι} {geo : ℝ}

structure Defect (b : Box) (σ geo : ℝ) where
  d : ℕ → ℝ
  nn : ∀ j, 0 ≤ d j
  D : ℝ
  sum : HasSum (fun j => (b.radius j)^4 * b.decay σ j * d j) D
  bound : D ≤ geo / b.a^2

namespace Defect
def weights (e : Defect b σ geo) : Weights σ where
  slow := b.a/b.L
  edge := b.a/b.R
  slow_range := ⟨(div_pos b.pos (b.pos.trans_le b.regular)).le,
    (div_le_one (b.pos.trans_le b.regular)).mpr b.regular⟩
  edge_pos := div_pos b.pos (b.pos.trans_le b.inside)
  d j := b.a^2 * (b.radius j)^4 * e.d j
  nn j := mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (e.nn j)
  geo := b.a^2 * e.D
  sum := by
    convert e.sum.mul_left (b.a^2) using 1
    ext j
    rw [b.dyadic]
    ring

theorem budget (e : Defect b σ geo) : e.weights.geo ≤ geo := by
  change b.a^2 * e.D ≤ geo
  rw [mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos b.pos)).mp e.bound

end Defect

/-- Five fields in a material row. The last two split the one adjoint
    expression into its bulk defect and the commutator on the cutoff
    annulus. A and the length scales are frozen, not differentiated. -/
structure Density (m : Material p ι H) (b : Box) (i : ι)
    (U E : Type*) [MeasurableSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α σ K geo : ℝ) where
  times : ∀ x ∈ b.domain, b.t x ∈ Ioo m.s.lo m.s.hi
  defect : Defect b σ geo
  data : Y → ℕ → AxialPoint → ℝ
  motion : X → ℕ → AxialPoint → ℝ
  mixed : X → ℕ → AxialPoint → ℝ
  bulk : X → ℕ → AxialPoint → ℝ
  cutoff : X → AxialPoint → ℝ
  q : ∀ y j, Pair U E b α K (b.radius j) (1/(b.radius j)^4)
    (b.A * b.decay σ j * ‖y‖/(b.radius j)^2) (data y j)
  qt : ∀ w j, Pair U E b α K (b.radius j) (1/((b.radius j)^4*b.L^2))
    (b.A * b.decay σ j * ‖w‖) (motion w j)
  qz : ∀ w j, Pair U E b α K (b.radius j) (1/((b.radius j)^4*b.L))
    (b.A * b.decay σ j * ‖w‖/b.radius j) (mixed w j)
  adj : ∀ w j, Pair U E b α K (b.radius j) (defect.d j)
    (b.A * b.decay σ j * ‖w‖) (bulk w j)
  boundary : ∀ w, Pair U E b α K b.R (1/b.R^6)
    (b.A * (b.a/b.R)^σ * ‖w‖) (cutoff w)
  source : ∀ y, ∀ x ∈ b.domain, ⟪m.q i (b.t x) (b.z x),m.data y (b.t x) (b.z x)⟫ =
    ∑' j, data y j x
  evolution : ∀ w, ∀ x ∈ b.domain,
    ⟪m.qt i (b.t x) (b.z x) - m.s.c (b.t x) • m.qzz i (b.t x) (b.z x),
      m.u w (b.t x) (b.z x)⟫ = ∑' j, motion w j x
  cross : ∀ w, ∀ x ∈ b.domain, -(2*m.s.c (b.t x)) *
    ⟪m.qz i (b.t x) (b.z x),m.dz w (b.t x) (b.z x)⟫ = ∑' j, mixed w j x
  normal : ∀ w, ∀ x ∈ b.domain,
    ⟪m.adj i (b.t x) (b.z x),m.u w (b.t x) (b.z x)⟫ = (∑' j, bulk w j x) + cutoff w x

namespace Density
variable (d : Density m b i U E α σ K geo)

def series (b : Box) (u : ℕ → AxialPoint → ℝ) := b.rescale (fun x => ∑' j, u j x)

theorem identity (b : Box) (u : ℕ → AxialPoint → ℝ) (x) :
    series b u x = ∑' j, b.rescale (u j) x := by
  unfold series Box.rescale
  rw [tsum_mul_left]

def row (hk : 0 ≤ K) (y : Y) (w : X) :
    Row U E b.domain α σ K ‖y‖ ‖w‖ (b.normalized m i (p.C y + p.N w)) where
  scale := d.defect.weights
  source := series b (d.data y)
  time := series b (d.motion w)
  axial := series b (d.mixed w)
  defect := series b (d.bulk w)
  cutoff := b.rescale (d.cutoff w)
  values x hx := by
    have mixed := d.cross w x hx
    rw [neg_mul] at mixed
    dsimp only [Box.normalized,series,Box.rescale]
    rw [map_add,m.source _ _ _ (d.times x hx),m.lower _ _ _ (d.times x hx),
      d.source y x hx,d.normal w x hx,d.evolution w x hx,←mixed]
    ring
  data := ⟨fun j => b.rescale (d.data y j),fun j => (d.q y j).data hk (norm_nonneg _),
    fun x _ => identity _ _ x⟩
  evolution := ⟨fun j => b.rescale (d.motion w j),fun j => (d.qt w j).time hk,
    fun x _ => identity _ _ x⟩
  mixed := ⟨fun j => b.rescale (d.mixed w j),fun j => (d.qz w j).mixed hk (norm_nonneg _),
    fun x _ => identity _ _ x⟩
  geometry := ⟨fun j => b.rescale (d.bulk w j),fun j => (d.adj w j).geometry hk,
    fun x _ => identity _ _ x⟩
  boundary := (d.boundary w).edge hk

end Density
end Ricci5.Kummer.MovingCap
