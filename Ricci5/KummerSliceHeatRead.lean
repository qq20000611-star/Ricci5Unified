import Ricci5.KummerSliceHeatConvolve

/-! # A compactly supported input density acting on one component of the first jet -/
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

theorem strong_family {v : Section X J} (m : 0 ≤ T) (h : Strong S v) :
    Family (single T m) S (fun _ => v) := by
  intro a b p j e d
  have g := (h a b p j e d).value
  exact ⟨g.near.mono fun _ n _ => n,uniform_single m g.zero,fun i => uniform_single m (g.one i)⟩

theorem Family.read (h : Family L S u) (j : a ∈ S.frames) (m : z ∈ a.map.target)
    (d : z ∈ slab T) (c : J) : FirstOrder L α (fun i => a.view (u i) c) z := by
  have q := h a j _ (a.time'.mpr d) (a.map.map_target m) c
  rwa [a.map.right_inv m] at q

structure Reader (S : Atlas X J T α) where
  frame : Frame X J
  mem : frame ∈ S.frames
  c : J
  o : Dir
  φ : Field
  support : Set Y
  compact : IsCompact support
  target : support ⊆ frame.map.target
  active : Active T φ support
  coeff : ∀ z ∈ support, Local T α φ z

namespace Reader
variable (q : Reader S)

def read (v : Section X J) (z : Y) := q.φ z * first q.o (q.frame.view v q.c) z

theorem global (k : Fraction α) (h : Family L S u) :
    Global L α (fun i => q.read (u i)) := by
  have a : Supported L (fun i => q.read (u i)) q.support :=
    ⟨q.active.1,fun i z m e => q.active.2 _ (L.sub i m)
      (left_ne_zero_of_mul (show q.φ z * _ ≠ 0 from e))⟩
  apply a.global q.compact k
  intro z b
  have d := h.read q.mem (q.target b) (q.active.1 b) q.c
  have v : Uniform L α (fun i => first q.o (q.frame.view (u i) q.c)) z := by
    cases q.o with
    | none => exact d.value
    | some j => exact d.space j
  exact v.mul (q.coeff z b)

theorem integrable {v : Section X J} (k : Fraction α) (d : z ∈ slab T)
    (h : Strong S v) {μ : Measure E} [IsFiniteMeasure μ] :
    Integrable (fun x => q.read v (z.1,z.2+x)) μ := by
  obtain ⟨M,_,b⟩ := q.global k (strong_family (show 0 ≤ T from d.1.trans d.2) h)
  exact integrable_shift k (b ()).1 (b ()).2 d

end Reader

end Ricci5.SliceHeat
