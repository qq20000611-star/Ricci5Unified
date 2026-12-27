import Ricci5.KummerSliceHeatAlgebra

/-! # Global Hölder estimates from compactly supported families of local germs -/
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

def Supported (L : Prefixes ι T) (f : ι → Field) (D : Set Y) :=
  D ⊆ slab T ∧ ∀ a, ∀ z ∈ slab (L.time a), f a z ≠ 0 → z ∈ D

theorem Supported.sup (p : Supported L f D) (c : IsCompact D)
    (l : ∀ z ∈ D, Uniform L α f z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a, Bdd (slab (L.time a)) (f a) (M*L.size a) := by
  let P := fun (M : ℝ) y => ∀ a, y ∈ slab (L.time a) → |f a y| ≤ M*L.size a
  have e (z) (j : z ∈ D) : ∃ M : ℝ, ∀ᶠ y in 𝓝[D] z, P M y := by
    obtain ⟨S,d,M,_,u⟩ := l z j
    exact ⟨M,mem_of_superset (nhdsWithin_mono _ p.1 d)
      (fun y w a k => (u a).1 _ ⟨w,k⟩)⟩
  obtain ⟨M,n,h⟩ := uniform_bound c (P:=P)
    (fun b r a q => (r a q).trans (mul_le_mul_of_nonneg_right b (L.nn a))) e
  refine ⟨_,n,fun a z j => ?_⟩
  by_cases t : f a z = 0
  · rw [t,abs_zero]
    exact mul_nonneg n (L.nn a)
  exact h z (p.2 a z j t) a j

def PairBound (L : Prefixes ι T) (α : ℝ) (f : ι → Field) (M : ℝ) (x : Y) :=
  ∀ a, x ∈ slab (L.time a) → Pair (L.time a) α (f a) (M*L.size a) x

theorem Uniform.pair (k : Fraction α) (l : Uniform L α f z) (_p : 0 ≤ M)
    (u : ∀ a, Bdd (slab (L.time a)) (f a) (M*L.size a)) :
    ∃ C, ∀ᶠ x in 𝓝[slab T] z, PairBound L α f C x := by
  obtain ⟨S,d,N,g,v⟩ := l
  obtain ⟨r,j,m⟩ := Metric.mem_nhdsWithin_iff.mp d
  let b := min 1 (r/2)
  have e : 0 < b := by unfold b; positivity
  have r₁ : b ≤ 1 := min_le_left _ _
  have r₂ : b ≤ r/2 := min_le_right _ _
  refine ⟨max N (2*M/b^α),?_⟩
  filter_upwards [d,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z e)] with x h t
  intro a i y q s o w
  have la := L.nn a
  rcases le_or_gt b s with l|l
  · apply (abs_sub _ _).trans
    apply (add_le_add (u a y q) (u a x i)).trans
    have bit := ((div_le_iff₀ (by positivity : 0 < b^α)).mp (le_max_right N (2*M/b^α))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow e.le l k.pos.le) (le_max_of_le_left g))
    rw [←two_mul,←mul_assoc,mul_right_comm _ (L.size a)]
    exact mul_le_mul_of_nonneg_right bit la
  have j : y ∈ S := by
    apply m
    refine ⟨?_,L.sub a q⟩
    rw [Metric.mem_ball] at t ⊢
    linarith [near_dist w (l.le.trans r₁),dist_triangle y x z]
  exact ((v a).2 ⟨h,i⟩ ⟨j,q⟩ o w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) la) (by positivity))

theorem Supported.global (a : Supported L f D) (c : IsCompact D)
    (k : Fraction α) (l : ∀ z ∈ D, Uniform L α f z) : Global L α f := by
  obtain ⟨M,p,u⟩ := a.sup c l
  have e (z) (j : z ∈ D) : ∃ C, ∀ᶠ y in 𝓝[D] z, PairBound L α f C y := by
    obtain ⟨C,h⟩ := (l z j).pair k p u
    exact ⟨C,h.filter_mono (nhdsWithin_mono _ a.1)⟩
  obtain ⟨C,g,b⟩ := uniform_bound c (P:=PairBound L α f)
    (fun j v i x y t r o q => (v i x y t r o q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right j (L.nn i)) (by positivity))) e
  refine ⟨max M C,le_max_of_le_left p,fun i => ⟨(u i).mono
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (L.nn i)),?_⟩⟩
  apply Osc.mono (M:=C*L.size i) _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (L.nn i))
  intro x j y h r t q
  by_cases w : f i x = 0
  · by_cases d : f i y = 0
    · have := L.nn i
      rw [w,d,sub_self,abs_zero]; positivity
    rw [abs_sub_comm]
    exact b y (a.2 i y h d) i h x j r t q.symm
  exact b x (a.2 i x j w) i j y h r t q

end Ricci5.SliceHeat
