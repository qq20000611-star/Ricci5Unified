import Ricci5.KummerCalculusComposition

/-! # Composition at second order, including both temporal endpoints -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Calculus

open Kummer.AxisHeat AtlasHeat Parametrix
open ProductAtlas (Mild mild)
variable {I : Type} [Fintype I] {T α : ℝ} {F : I → Field} {φ : (I → ℝ) → ℝ} {z : Y}

theorem second (k : Fraction α) (p : 0 < T) (h : ∀ i, Second T α (F i) z)
    (s : ContDiffAt ℝ 3 φ (vec F z)) : Second T α (post φ F) z := by
  have g := fun i => (h i).value
  have a := s.of_le (show 2 ≤ (3 : WithTop ℕ∞) by norm_num)
  have d : ∀ᶠ y in 𝓝[slab T] z,
      (∀ i, Smooth T (F i) y) ∧ ContDiffAt ℝ 2 φ (vec F y) :=
    (eventually_all.mpr (fun i => (h i).smooth)).and
      ((close k g).eventually (a.eventually (by norm_num)))
  have u (i : I) := first k g (partial_smooth (n:=2) s i)
  refine ⟨d.mono fun _ e => smooth_at e.2 e.1,first k g a,fun j => ?_,?_⟩
  · exact (First.total fun i => (u i).mul ((h i).space j)).congr
      ((derivative k g a).mono fun _ e => (e.2 j).symm)
  apply (Local.total fun i => (u i).zero.mul (h i).time).congr
  filter_upwards [d,self_mem_nhdsWithin] with y l m
  exact (temporal m p l.1 (l.2.differentiableAt (by norm_num))).symm

omit [Fintype I] in
theorem combine {I' : Type} {G : I' → Field} (h : ∀ i, Second T α (F i) z)
    (g : ∀ i, Second T α (G i) z) : ∀ i, Second T α (Sum.elim F G i) z
  | .inl i => h i
  | .inr i => g i

theorem location (k : Fraction α) (p : 0 < T) (i : Ix) :
    Second T α (fun y => y.2 i) z :=
  Second.c3 k p ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.contDiffAt.comp z contDiffAt_snd)

end Ricci5.Calculus
