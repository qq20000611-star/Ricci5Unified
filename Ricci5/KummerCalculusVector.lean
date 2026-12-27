import Ricci5.KummerProductAtlasLinear

/-! # Composition on the closed parabolic slab -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Calculus

open Kummer.AxisHeat AtlasHeat Parametrix
open ProductAtlas (Mild mild)
variable {I : Type} [Fintype I] {T α : ℝ} {F : I → Field} {φ : (I → ℝ) → ℝ} {z : Y}

def vec (F : I → Field) (z : Y) : I → ℝ := fun i => F i z
def post (φ : (I → ℝ) → ℝ) (F : I → Field) : Field := φ ∘ vec F

theorem zero (k : Fraction α) (h : ∀ i, Local T α (F i) z)
    (s : ContDiffAt ℝ 1 φ (vec F z)) : Local T α (post φ F) z :=
  ((Mild.pi fun i => mild k (h i)).comp s).scalar

theorem half (k : Fraction α) (h : ∀ i, First T α (F i) z)
    (s : ContDiffAt ℝ 1 φ (vec F z)) : Half T α (post φ F) z := by
  have q : Mild T α (vec F) z := Mild.pi fun i => mild k (h i).zero
  obtain ⟨D,d,M,p,u,_⟩ := (q.comp s).scalar
  choose D' d' B b e f using fun i => (h i).half
  obtain ⟨K,S,m,g⟩ := s.exists_lipschitzOnWith
  have c := Finset.sum_nonneg (s:=Finset.univ) (f:=B) (fun i _ => b i)
  refine ⟨D ∩ (⋂ i, D' i) ∩ vec F ⁻¹' S,
    inter_mem (inter_mem d (Filter.iInter_mem.mpr d')) (q.cont m),M+K*(∑ i, B i),
    by positivity,fun _ a => (u _ a.1.1).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro x a y l r n j w
  rw [←Real.dist_eq]
  apply (g.dist_le_mul _ l.2 _ a.2).trans
  rw [add_mul,mul_assoc]
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  exact (f i (mem_iInter.mp a.1.2 i) (mem_iInter.mp l.1.2 i) n j w).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => b i)
      (Finset.mem_univ i)) (by positivity))

end Ricci5.Calculus
