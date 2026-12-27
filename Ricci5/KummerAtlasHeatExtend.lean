import Ricci5.KummerAtlasHeatChange

/-! # Uniform extension estimates from local control on compact supports -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

def Active (T : ℝ) (F : Field) (D : Set Y) :=
  D ⊆ slab T ∧ ∀ z ∈ slab T, F z ≠ 0 → z ∈ D

theorem Active.bound (a : Active T F D) (c : IsCompact D)
    (l : ∀ z ∈ D, Local T α F z) :
    ∃ M : ℝ, 0 ≤ M ∧ Bdd (slab T) F M := by
  have e (z) (j : z ∈ D) : ∃ M : ℝ, ∀ᶠ y in 𝓝[D] z, |F y| ≤ M := by
    obtain ⟨S,d,M,_,u,_⟩ := l z j
    exact ⟨M,(mem_of_superset (nhdsWithin_mono _ a.1 d) (fun x w => u x w))⟩
  obtain ⟨M,p,h⟩ := uniform_bound c (P:=fun M y => |F y| ≤ M) (fun g r => r.trans g) e
  refine ⟨_,p,fun z j => ?_⟩
  by_cases f : F z = 0
  · rwa [f,abs_zero]
  exact h z (a.2 z j f)

def Pair (T α : ℝ) (F : Field) (M : ℝ) (z : Y) :=
  ∀ y ∈ slab T, ∀ r : ℝ, 0 < r → Near z y r → |F y - F z| ≤ M*r^α

lemma Local.pair (k : Fraction α) (l : Local T α F z) (p : 0 ≤ M)
    (u : Bdd (slab T) F M) :
    ∃ C, ∀ᶠ x in 𝓝[slab T] z, Pair T α F C x := by
  obtain ⟨S,d,N,_,_,v⟩ := l
  obtain ⟨r,g,m⟩ := Metric.mem_nhdsWithin_iff.mp d
  let b := min 1 (r/2)
  have e : 0 < b := by unfold b; positivity
  have r₁ : b ≤ 1 := min_le_left _ _
  have r₂ : b ≤ r/2 := min_le_right _ _
  refine ⟨max N (2*M/b^α),?_⟩
  filter_upwards [d,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z e)]
    with x h t j
  intro y q s i a
  rcases le_or_gt b s with w|w
  · apply (abs_sub _ _).trans
    apply (add_le_add (u y q) (u x t)).trans
    rw [←two_mul]
    exact ((div_le_iff₀ (by positivity : 0 < b^α)).mp (le_max_right N _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow e.le w k.pos.le) (le_max_of_le_right (by positivity)))
  apply (v h (m (show y ∈ Metric.ball z r ∩ slab T from ⟨?_,q⟩)) i a).trans
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  rw [Metric.mem_ball] at j ⊢
  linarith [near_dist a (w.le.trans r₁),dist_triangle y x z]

theorem Active.osc (a : Active T F D) (c : IsCompact D)
    (k : Fraction α) (l : ∀ z ∈ D, Local T α F z) :
    ∃ M : ℝ, 0 ≤ M ∧ Osc (slab T) F α M := by
  obtain ⟨M,p,u⟩ := a.bound c l
  have e (z) (j : z ∈ D) : ∃ C, ∀ᶠ y in 𝓝[D] z, Pair T α F C y := by
    obtain ⟨C,f⟩ := (l z j).pair k p u
    exact ⟨C,f.filter_mono (nhdsWithin_mono _ a.1)⟩
  obtain ⟨C,g,b⟩ := uniform_bound c (P:=Pair T α F) (fun i v y t r o q =>
    (v y t r o q).trans (mul_le_mul_of_nonneg_right i (by positivity))) e
  refine ⟨C,g,?_⟩
  intro x j y h r t q
  by_cases w : F x = 0
  · by_cases d : F y = 0
    · rw [w,d,sub_self,abs_zero]; positivity
    rw [abs_sub_comm]
    exact b y (a.2 y h d) x j r t q.symm
  exact b x (a.2 x j w) y h r t q

end Ricci5.AtlasHeat
