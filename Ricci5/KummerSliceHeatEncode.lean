import Ricci5.KummerSliceHeatBuild

/-! # Uniform encoding of compactly supported forcing and feedback terms -/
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

variable {X J : Type} [TopologicalSpace X] [Fintype J] {S : Atlas X J T α}
  {a b : Frame X J} {p : ℝ × X} {u : ι → Section X J}
open scoped Classical

def Output (L : Prefixes ι T) (S : Atlas X J T α) (u : ι → Section X J) :=
  ∀ a ∈ S.frames, ∀ z ∈ a.map.target, z ∈ slab T → ∀ d, Uniform L α (fun i => a.view (u i) d) z

structure Feedback (S : Atlas X J T α) (R : Section X J → Section X J) : Prop where
  bounded : ∀ {ι : Type} {L : Prefixes ι T} {u : ι → Section X J},
    Family L S u → Output L S (fun i => R (u i))
  sub : ∀ {u v}, Strong S u → Strong S v → EqOn (R (u-v)) (R u - R v) (zone T X)

variable (c : Cover S B)

omit [Fintype J] in
theorem encode [T2Space X] (k : Fraction α) (f : Output L S u) (i : c.Index) :
    Global L α (fun a => c.encode (u a) i) := by
  have a : Supported L (fun a => c.encode (u a) i) (i.1.val.piece ∩ slab T) :=
    ⟨inter_subset_right,fun a z h g => ⟨Classical.byContradiction fun e => g (c.encode_off i e),L.sub a h⟩⟩
  apply a.global (i.1.val.compact.inter_right (isClosed_Icc.preimage continuous_fst)) k
  intro z j
  have d := i.1.val.inside' j.1
  have e := c.smooth_part i.1 i.1.val.frame d j.2
  apply ((f _ i.1.val.frame _ d j.2 i.2).mul (Local.c1 k (e.of_le (by simp)))).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (i.1.val.a.map.open_target.mem_nhds d)] with y w
  exact fun _ => (c.encode_eq i w).symm

omit [Fintype J] in
theorem encode_eqOn {v w : Section X J} (h : EqOn v w (zone T X)) (i : c.Index)
    (x : z ∈ slab T) : c.encode v i z = c.encode w i z := by
  rw [Cover.encode,Cover.encode,Frame.view,Frame.view,h (i.1.val.a.time'.mpr x)]

theorem build_sub (U V : c.Index → Tower) : c.build (U-V) = c.build U - c.build V := by
  funext p
  simp only [Cover.build,Cover.decode,Finset.sum_apply,Pi.sub_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases q : p ∈ i.1.val.a.map.source
  · rw [Patch.atom,Patch.atom,Patch.atom,i.1.val.push_at q,i.1.val.push_at q,
      i.1.val.push_at q,←map_sub]
    congr 1
    funext d
    simp [mul_sub]
  simp [Patch.atom,Patch.push,q]

end Ricci5.SliceHeat
