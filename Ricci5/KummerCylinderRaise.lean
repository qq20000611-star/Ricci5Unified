import Ricci5.KummerCylinderSpatial
import Ricci5.KummerCylinderTemporal

/-! # Recovering the spatial smoothness of the limit from two regular jets -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {p : Ultrafilter I} {β : ℝ}

theorem Controlled.drop (c : Controlled l T β f z) (a : 0 < α) (b : α ≤ β) :
    Controlled l T α f z := by
  obtain ⟨D,d,M,u,v⟩ := c
  refine ⟨_,d,2*M,by positivity,?_⟩
  filter_upwards [v] with n h
  refine ⟨h.1.mono (by linarith),?_⟩
  intro x m y w r t s
  rcases le_total r 1 with q|q
  · apply (h.2 m w t s).trans
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge t q b)
      (by positivity) (by positivity)
  apply (abs_sub _ _).trans
  have i := Real.one_le_rpow q a.le
  exact (add_le_add (h.1 y w) (h.1 x m)).trans (by nlinarith)

theorem raise {n : ℕ} (a : z ∈ slab T)
    (d : ∀ᶠ y in 𝓝[slab T] z, SpatialAt F y)
    (b : ∀ i, ContDiffAt ℝ n (slice (ds i F) z.1) z.2) :
    ContDiffAt ℝ ((n:WithTop ℕ∞)+1) (slice F z.1) z.2 := by
  let A := fun x => grad fun i => ds i F (z.1,x)
  have g : ∀ᶠ x in 𝓝 z.2, HasFDerivAt (slice F z.1) (A x) x := by
    filter_upwards [(space_slice a).eventually d] with y h
    simp only [A,grad_fderiv]
    exact DifferentiableAt.hasFDerivAt h
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨A,⟨_,g,fun _ m => m⟩,?_⟩
  exact ContDiffAt.sum fun i _ => (b i).smul contDiffAt_const

theorem once (a : z ∈ slab T) (k : Fraction α) (b : First T α F z) :
    ContDiffAt ℝ 1 (slice F z.1) z.2 := by
  suffices ∀ i, ContDiffAt ℝ 0 (slice (ds i F) z.1) z.2 from by
    simpa using raise (n:=0) a b.near this
  intro i
  obtain ⟨D,d,M,_,_,h⟩ := b.one i
  exact contDiffAt_zero.mpr ⟨_,(space_slice a).eventually d,
    (h.cont k.pos).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ j => j)⟩

theorem twice (a : z ∈ slab T) (k : Fraction α) (b : First T α F z)
    (c : ∀ i, First T α (ds i F) z) : ContDiffAt ℝ 2 (slice F z.1) z.2 := by
  simpa [one_add_one_eq_two] using raise (n:=1) a b.near (fun i => once a k (c i))

end Ricci5.Cylinder
