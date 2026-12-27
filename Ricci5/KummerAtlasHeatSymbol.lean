import Ricci5.KummerAtlasHeatLinear

/-! # The transformed principal and first order coefficients, with exact contraction -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {f : E → ℝ} (L : BasisChange) {J : Type*}

theorem swap_four (f : Ix → Ix → Ix → Ix → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simpa only [Fintype.sum_prod_type] using
    Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun (u v : Ix × Ix) => f u.1 u.2 v.1 v.2)

namespace Coeff
variable (q : Coeff J)

def transform : Coeff J where
  A k l y := ∑ i, ∑ j, L (e i) k * (q.A i j (change L.symm y) * L (e j) l)
  B c d k y := ∑ i, q.B c d i (change L.symm y) * L (e i) k
  D c d y := q.D c d (change L.symm y)

theorem principal_transform (h : Smooth T F (change L z)) :
    q.principal T (F ∘ change L) z = (q.transform L).principal T F (change L z) := by
  rw [principal,principal,show rate T (F ∘ change L) z = rate T F (change L z) from rfl]
  congr 1
  simp only [ds_twice_linear L h,transform,change_inv,Finset.sum_mul,Finset.mul_sum]
  rw [swap_four]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem contract_transform (h : Smooth T F (change L z)) (c d : J) :
    q.contract c d (F ∘ change L) z = (q.transform L).contract c d F (change L z) := by
  have r : SpatialAt F (change L z) := h.space.differentiableAt (by simp)
  simp only [contract,ds_linear L r,transform,change_inv,Function.comp_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem act_transform [Fintype J] {U : J → Field} (h : ∀ c, Smooth T (U c) (change L z)) (d : J) :
    q.act T (fun c => U c ∘ change L) d z = (q.transform L).act T U d (change L z) := by
  simp only [act,q.principal_transform L (h d),fun c => q.contract_transform L (h c) d c]

theorem regular {q : Coeff J} (r : Regular T α q (change L.symm z)) :
    Regular T α (q.transform L) z := by
  have c : ContDiffAt ℝ 1 L.symm z.2 := L.symm.contDiff.contDiffAt
  exact ⟨fun k l => Local.total fun i => Local.total fun j =>
    (Local.const (L (e i) k)).mul (((r.A i j).comp c).mul (Local.const (L (e j) l))),
    fun d l k => Local.total fun i => ((r.B d l i).comp c).mul (Local.const (L (e i) k)),
    fun d l => (r.D d l).comp c⟩

end Coeff

end Ricci5.AtlasHeat
