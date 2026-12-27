import Ricci5.KummerAtlasHeatOverlap

/-! # Localization of sections, with the partition factor on the source side -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {X : Type*} [TopologicalSpace X] {J : Type*}

variable {S : Atlas X J T α} {p : ℝ × X} {u v : Section X J}

namespace Cover
open scoped Classical
variable (c : Cover S B)

abbrev Index := c.tiles × J

def encode (u : Section X J) (i : c.Index) (z : Y) :=
  i.1.val.β z / c.mass (i.1.val.a.map.symm z) * i.1.val.a.view u i.2 z

theorem encode_at (i : c.Index) (h : p ∈ i.1.val.a.map.source) :
    c.encode u i (i.1.val.a.map p) = c.part i.1 p * i.1.val.a.pick p.2 (u p) i.2 := by
  rw [encode,Frame.view_at _ _ _ h,OpenPartialHomeomorph.left_inv _ h,part,Patch.weight_eq _ h]

theorem encode_eq (i : c.Index) (h : z ∈ i.1.val.a.map.target) :
    c.encode u i z =
      c.part i.1 (i.1.val.a.map.symm z) * i.1.val.a.view u i.2 z := by
  rw [encode,part,Patch.weight_eq _ (i.1.val.a.map.map_target h),
    OpenPartialHomeomorph.right_inv _ h]

theorem encode_off (i : c.Index) (h : z ∉ i.1.val.piece) : c.encode u i z = 0 := by
  simp [encode,i.1.val.off h]

variable [T2Space X]

theorem encode_local (i : c.Index) (h : z ∈ i.1.val.a.map.target)
    (a : z ∈ slab T) (k : Fraction α)
    (m : Local T α (i.1.val.a.view u i.2) z) :
    Local T α (c.encode u i) z := by
  have e := c.smooth_part i.1 i.1.val.frame h a
  apply ((Local.c1 k (e.of_le (by simp))).mul m).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (i.1.val.a.map.open_target.mem_nhds h)] with y w
  exact (c.encode_eq i w).symm

def Forcing (S : Atlas X J T α) (f : Section X J) :=
  ∀ a ∈ S.frames, ∀ z ∈ a.map.target, z ∈ slab T → ∀ d, Local T α (a.view f d) z

theorem good (k : Fraction α) (f : Forcing S u) (i : c.Index) :
    Good T α (c.encode u i) := by
  refine ⟨i.1.val.piece ∩ slab T,
    ⟨inter_subset_right,fun z h g => ⟨Classical.byContradiction fun e => g (c.encode_off i e),h⟩⟩,
    i.1.val.compact.inter_right (isClosed_Icc.preimage continuous_fst),?_⟩
  exact fun z j => ⟨c.encode_local i (i.1.val.inside' j.1) j.2 k
    (f _ i.1.val.frame _ (i.1.val.inside' j.1) j.2 _),contDiffAt_id⟩

variable [Fintype J]

theorem encoded_source (k : Fraction α) (f : Forcing S u) :
    ∃ M, Source T α M (localize T (c.encode u)) := source k (c.good k f)

end Cover

end Ricci5.AtlasHeat
