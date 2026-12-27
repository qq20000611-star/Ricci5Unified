import Ricci5.KummerAtlasHeatEncode

/-! # The entire chart commutator acts as a lower order perturbation -/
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

variable [Fintype J]

def link (i : c.Index) (j : c.Index × Dir) (z : Y) :=
  -c.encode (j.1.1.val.output j.1.2 j.2) i z

def rechart (i : c.Index) (j : c.Index × Dir) :=
  i.1.val.a.between j.1.1.val.a

def offset := drift T c.link c.rechart (fun _ j => j.1) (fun _ j => j.2)

theorem ready [T2Space X] (k : Fraction α) (t : 0 < T) (i : c.Index)
    (j : c.Index × Dir) : Ready T α (c.link i j) (c.rechart i j) := by
  let d := i.1.val
  let w := j.1.1.val
  have h : Active T (c.link i j) (d.shared w ∩ slab T) := by
    refine ⟨inter_subset_right,fun z l r => ⟨?_,l⟩⟩
    have s : z ∈ d.piece := by
      by_contra p
      apply r
      rw [link,c.encode_off i p,neg_zero]
    have g := d.inside' s
    have m : d.a.map.symm z ∈ w.carrier := by
      by_contra a
      apply r
      rw [link,encode,Frame.view,w.output_zero _ _ a,map_zero,Pi.zero_apply,mul_zero,neg_zero]
    exact ⟨d.a.map.symm z,⟨⟨z,s,rfl⟩,m⟩,d.a.map.right_inv g⟩
  refine ⟨_,h,(d.shared_compact w).inter_right (isClosed_Icc.preimage continuous_fst),?_⟩
  intro y a
  obtain ⟨e,g⟩ := d.shared_mem a.1
  have j' := w.read_output j.1.2 j.2 i.2 d.frame k t e a.2 g
  exact ⟨(c.encode_local i e a.2 k j').neg,
    (S.smooth _ d.frame _ w.frame _ (d.a.target.mp e) (w.a.source.mp g)).1.of_le (by simp)⟩

theorem lower [T2Space X] (k : Fraction α) (t : 0 < T) : Lower T α c.offset :=
  lower_drift k (c.ready k t) _ _

def A (i : c.Index) := i.1.val.excess

omit [Fintype J] in
theorem frozen (k : Fraction α) (b : 0 < B) : Frozen T α B c.A :=
  fun i => i.1.val.frozen k b

def operator : (c.Index → Tower) → c.Index → Field :=
  (fun U => localize T (mainRow c.A U)) + c.offset

theorem solvable [T2Space X] (k : Fraction α) (t : 0 < T) (b : 0 < B) (l : T ≤ B^2) :
    Solvable T α c.operator :=
  (c.frozen k b).inverse k t.le b l (c.lower k t)

end Cover

end Ricci5.AtlasHeat
