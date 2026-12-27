import Ricci5.KummerTransverseSum
import Ricci5.KummerTransverseSmooth

/-! # Coefficient calculus for the weighted families used in the heat inverse -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

theorem Germ.mul {h : X → Field} (e : Germ L α f x z) (s : Coefficient T α h x z) :
    Germ L α (fun p a y => h p y * f p a y) x z := by
  obtain ⟨K,m,D,d,M,p,b⟩ := e
  obtain ⟨U,l,V,v,N,q,g⟩ := s
  refine ⟨_,inter_mem m l,_,inter_mem d v,2*N*M,by positivity,fun u j a => ⟨?_,?_⟩⟩
  · intro y r
    rw [abs_mul]
    exact (mul_le_mul (((g u j.2).1 _ r.1.2).trans (by linarith : N ≤ 2*N))
      ((b u j.1 a).1 _ ⟨r.1.1,r.2⟩) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  intro x i y k r h' n
  have A := mul_le_mul ((g u j.2).1 _ k.1.2)
    ((b u j.1 a).2 ⟨i.1.1,i.2⟩ ⟨k.1.1,k.2⟩ h' n) (abs_nonneg _) q
  have B := mul_le_mul ((g u j.2).2 i.1.2 k.1.2 h' n)
    ((b u j.1 a).1 _ ⟨i.1.1,i.2⟩) (abs_nonneg _) (by positivity)
  rw [←abs_mul] at A B
  apply (abs_sub_le _ (h u y*f u a x) _).trans
  rw [←mul_sub,←sub_mul]
  exact (add_le_add A B).trans_eq (by ring)

theorem Germ.map {P : Type} [TopologicalSpace P] {p : P} {u : P → X}
    (h : Germ L α f (u p) z) (s : ContinuousAt u p) :
    Germ L α (fun y => f (u y)) p z := by
  obtain ⟨_,k,_,d,_,m,b⟩ := h
  exact ⟨_,s k,_,d,_,m,fun _ i => b _ i⟩

theorem Germ.const {f : ι → Field} (h : Uniform L α f z) (x : X) :
    Germ L α (fun _ => f) x z := by
  obtain ⟨_,d,_,m,b⟩ := h
  exact ⟨_,univ_mem,_,d,_,m,fun _ _ => b⟩

end Ricci5.Transverse
