import Ricci5.KummerSliceHeatRead

/-! # Linearity of sampled value and derivative integrals on strong sections -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {ι : Type} {L : Prefixes ι T} {f g h : ι → Field}

variable {X J : Type} [TopologicalSpace X] {S : Atlas X J T α}
  {a b : Frame X J} {p : ℝ × X} {u : ι → Section X J}
open scoped Classical

variable {v w₀ : Section X J} {q : Reader S} {μ : Measure E} [IsFiniteMeasure μ]

theorem strong_at (h : Strong S v) (g : a ∈ S.frames) (m : z ∈ a.map.target)
    (d : z ∈ slab T) (j : J) : SpatialAt (a.view v j) z := by
  have e := (h a g _ (a.time'.mpr d) (a.map.map_target m) j).value.near
  rw [a.map.right_inv m] at e
  exact e.self_of_nhdsWithin d

namespace Reader
variable (q)

theorem sub (h : Strong S v) (l : Strong S w₀) (d : z ∈ slab T) :
    q.read (v-w₀) z = q.read v z - q.read w₀ z := by
  by_cases b : q.φ z = 0
  · simp [read,b]
  have m := q.target (q.active.2 z d b)
  have e : q.frame.view (v-w₀) q.c = q.frame.view v q.c - q.frame.view w₀ q.c := by
    funext y; simp [Frame.view]
  rw [read,read,read,e,←mul_sub]
  cases q.o with
  | none => rfl
  | some i =>
    have a := strong_at h q.mem m d q.c
    have u := strong_at l q.mem m d q.c
    simp only [first,ds,show slice (q.frame.view v q.c - q.frame.view w₀ q.c) z.1 =
      slice (q.frame.view v q.c) z.1 - slice (q.frame.view w₀ q.c) z.1 from rfl,
      fderiv_sub a u,_root_.sub_apply]

theorem scale (h : Strong S v) (d : z ∈ slab T) (r : ℝ) :
    q.read (r • v) z = r * q.read v z := by
  by_cases b : q.φ z = 0
  · simp [read,b]
  have m := q.target (q.active.2 z d b)
  have e : q.frame.view (r • v) q.c = r • q.frame.view v q.c := by
    funext y; simp [Frame.view]
  rw [read,read,e,mul_left_comm]
  cases q.o with
  | none => rfl
  | some i =>
    have a := strong_at h q.mem m d q.c
    rw [first,ds,ds,show slice (r • q.frame.view v q.c) z.1 =
      r • slice (q.frame.view v q.c) z.1 from rfl,(a.hasFDerivAt.const_smul r).fderiv]
    rfl

theorem convolve_sub (k : Fraction α) (h : Strong S v) (l : Strong S w₀) (d : z ∈ slab T)
    (μ : Measure E) [IsFiniteMeasure μ] :
    convolve μ (q.read (v-w₀)) z = convolve μ (q.read v) z - convolve μ (q.read w₀) z := by
  unfold convolve
  rw [← integral_sub (q.integrable k d h) (q.integrable k d l)]
  exact integral_congr_ae (ae_of_all _ fun x => q.sub h l (z:=(z.1,z.2+x)) d)

theorem convolve_scale (h : Strong S v) (d : z ∈ slab T) (r : ℝ) (μ : Measure E) :
    convolve μ (q.read (r • v)) z = r * convolve μ (q.read v) z := by
  unfold convolve
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => q.scale h (z:=(z.1,z.2+x)) d r)

end Reader

end Ricci5.SliceHeat
