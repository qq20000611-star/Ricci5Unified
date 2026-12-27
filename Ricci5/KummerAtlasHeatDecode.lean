import Ricci5.KummerAtlasHeatLower

/-! # An exact right inverse to reconstruction at order zero -/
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

def decode (f : c.Index → Field) : Section X J :=
  ∑ i : c.Index, i.1.val.atom i.2 (f i)

def build (U : c.Index → Tower) := c.decode fun i => U i []

def error (U : c.Index → Tower) : Section X J :=
  ∑ i : c.Index, i.1.val.error i.2 (U i)

def image (U : c.Index → Tower) (i : c.Index) :=
  i.1.val.lead (U i)

theorem block (v : c.tiles) (u : Section X J) (p : ℝ × X) :
    ∑ d : J, v.val.atom d (c.encode u (v,d)) p =
      (v.val.weight p * c.part v p) • u p := by
  by_cases h : p ∈ v.val.a.map.source
  · apply (v.val.a.pick p.2).injective
    rw [map_sum,map_smul]
    funext e
    simp only [Finset.sum_apply,v.val.atom_at _ h,LinearEquiv.apply_symm_apply]
    have r (d : J) := c.encode_at (u:=u) (v,d) h
    change ∑ d, Pi.single d (v.val.weight p * c.encode u (v,d) (v.val.a.map p)) e = _
    simp [r,Pi.single_apply,mul_assoc]
  have n : p ∉ v.val.carrier := fun w => h (v.val.carrier_mem w).1
  simp [v.val.weight_off n,fun d => v.val.atom_zero (F:=c.encode u (v,d)) d n]

theorem decode_encode (u : Section X J) (h : p ∈ zone T X) :
    c.decode (c.encode u) p = u p := by
  rw [decode,Finset.sum_apply,Fintype.sum_prod_type]
  simp only [c.block,←Finset.sum_smul,c.partition h,one_smul]

theorem decode_eq {f g : c.Index → Field} (h : p ∈ zone T X)
    (q : ∀ i, EqOn (f i) (g i) (slab T)) : c.decode f p = c.decode g p := by
  simp only [decode,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases x : p ∈ i.1.val.a.map.source
  · rw [i.1.val.atom_at _ x,i.1.val.atom_at _ x,q i (i.1.val.a.time.mpr h)]
  have l : p ∉ i.1.val.carrier := fun u => x (i.1.val.carrier_mem u).1
  rw [Patch.atom_zero _ _ l,Patch.atom_zero _ _ l]

theorem initial {U : c.Index → Tower} (q : Control T α M U) (x : X) :
    c.build U (0,x) = 0 := by
  rw [build,decode,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : (0,x) ∈ i.1.val.a.map.source
  · rw [Patch.atom_at _ _ h,show U i [] (i.1.val.a.map (0,x)) = 0 from q.start _ _]
    simp
  exact i.1.val.atom_zero _ (fun u => h (i.1.val.carrier_mem u).1)

end Cover

end Ricci5.AtlasHeat
