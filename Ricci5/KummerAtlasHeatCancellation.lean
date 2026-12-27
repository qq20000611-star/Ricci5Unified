import Ricci5.KummerAtlasHeatDecode

/-! # Exact cancellation of all first order commutators in the finite system -/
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

variable {U : c.Index → Tower}

omit [Fintype J] in
theorem encode_sub (u v : Section X J) (i : c.Index) (z : Y) :
    c.encode (u-v) i z = c.encode u i z - c.encode v i z := by
  simp [encode,Frame.view,mul_sub]

theorem offset_eq (U : c.Index → Tower) (i : c.Index) (h : z ∈ slab T) :
    c.offset U i z = -c.encode (c.error U) i z := by
  rw [offset,drift,localize,ext_eq _ h,Fintype.sum_prod_type]
  by_cases x : z ∈ i.1.val.a.map.target
  · let p := i.1.val.a.map.symm z
    have r (j : c.Index) (o : Dir) :
        change (c.rechart i (j,o)) z = j.1.val.a.map p := rfl
    simp only [r,link,encode,Frame.view,error,Finset.sum_apply,Patch.error,map_sum,
      map_smul,Pi.smul_apply,smul_eq_mul,neg_mul,Finset.sum_neg_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro o _
    unfold p
    ring
  have u := fun f => c.encode_off (u:=f) i (fun e => x (i.1.val.inside' e))
  simp [link,u]

theorem read_system (h : Satisfies T c.operator (localize T (c.encode u)) U)
    (i : c.Index) : EqOn (c.image U i) (c.encode (u-c.error U) i) (slab T) := by
  intro z y
  have j := h i z y
  simp only [operator,Pi.add_apply,localize,ext_eq _ y,c.offset_eq U i y] at j
  rw [c.encode_sub]
  change P (U i) z - mainRow c.A U i z = _
  rw [j]
  ring

theorem act [T2Space X] (e : Coherent S) (k : Fraction α) (t : 0 < T)
    (q : Control T α M U) {a : Frame X J} (x : a ∈ S.frames)
    (j : p ∈ zone T X) (b : p ∈ a.map.source) :
    At T a (c.build U) p ∧
      a.op T (c.build U) p = c.decode (c.image U) p + c.error U p := by
  have d (i : c.Index) := i.1.val.action e x i.2 k t j b (q.par i) q.nn
  obtain ⟨w,r⟩ := Frame.op_sum Finset.univ t j (w:=fun i : c.Index =>
    i.1.val.atom i.2 (U i [])) (fun i => (d i).1)
  refine ⟨w,r.trans ?_⟩
  simp only [decode,error,image,Finset.sum_apply,fun i => (d i).2,Finset.sum_add_distrib]

theorem equation [T2Space X] (e : Coherent S) (k : Fraction α) (t : 0 < T)
    (q : Control T α M U) (h : Satisfies T c.operator (localize T (c.encode u)) U)
    {a : Frame X J} (x : a ∈ S.frames) (j : p ∈ zone T X) (b : p ∈ a.map.source) :
    At T a (c.build U) p ∧ a.op T (c.build U) p = u p := by
  obtain ⟨w,f⟩ := c.act e k t q x j b
  refine ⟨w,?_⟩
  rw [f,c.decode_eq j (c.read_system h),c.decode_encode _ j,Pi.sub_apply,sub_add_cancel]

end Cover

end Ricci5.AtlasHeat
