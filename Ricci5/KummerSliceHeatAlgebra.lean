import Ricci5.KummerSliceHeatFamily

/-! # Uniform local estimates under finite synthesis, multipliers and changes of frame -/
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

namespace Uniform

theorem total {J : Type*} [Fintype J] {u : J → ι → Field} (v : ∀ j, Uniform L α (u j) z) :
    Uniform L α (fun a y => ∑ j, u j a y) z := by
  classical
  suffices ∀ s : Finset J, Uniform L α (fun a y => ∑ j ∈ s, u j a y) z from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using! (zero L α z)
  | insert i s p ih =>
    simp only [Finset.sum_insert p]
    exact (v i).add ih

theorem mul (p : Uniform L α f z) (l : Local T α F z) :
    Uniform L α (fun a y => F y * f a y) z := by
  obtain ⟨D,d,M,p,b⟩ := p
  obtain ⟨S,k,N,q,i,j⟩ := l
  refine ⟨_,inter_mem d k,2*N*M,by positivity,fun a => ⟨?_,?_⟩⟩
  · intro x h
    rw [abs_mul]
    refine (mul_le_mul ((i _ h.1.2).trans (by linarith : N ≤ 2*N))
      ((b a).1 _ ⟨h.1.1,h.2⟩) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  intro x u y v r e n
  have A := mul_le_mul (i _ v.1.2) ((b a).2 ⟨u.1.1,u.2⟩ ⟨v.1.1,v.2⟩ e n) (abs_nonneg _) q
  have B := mul_le_mul (j u.1.2 v.1.2 e n) ((b a).1 x ⟨u.1.1,u.2⟩) (abs_nonneg _) (by positivity)
  rw [←abs_mul] at A B
  apply (abs_sub_le _ (F y*f a x) _).trans
  rw [←mul_sub,←sub_mul]
  exact (add_le_add A B).trans_eq (by ring)

theorem comp {u : E → E} (a : Uniform L α f (change u z)) (h : ContDiffAt ℝ 1 u z.2) :
    Uniform L α (fun i y => f i (change u y)) z := by
  obtain ⟨C,D,d,v⟩ := h.exists_lipschitzOnWith
  obtain ⟨S,l,M,p,b⟩ := a
  have c : ContinuousAt (change u) z :=
    continuousAt_fst.prodMk_nhds (h.continuousAt.comp continuousAt_snd)
  have e : ∀ᶠ y in 𝓝[slab T] z, change u y ∈ S :=
    c.continuousWithinAt.tendsto_nhdsWithin (fun _ w => w) l
  have t : ∀ᶠ y in 𝓝[slab T] z, y.2 ∈ D :=
    mem_nhdsWithin_of_mem_nhds (continuousAt_snd d)
  let K : ℝ := max 1 C
  have g1 : 1 ≤ K := le_max_left _ _
  have m : 0 < K := zero_lt_one.trans_le g1
  refine ⟨_,e.and t,M + M*K^α,by positivity,fun i => ⟨?_,?_⟩⟩
  · exact fun _ y => ((b i).1 _ ⟨y.1.1,y.2⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (L.nn i))
  intro x a y g r w n
  have j := change_near (g:=u) g1 ((v.dist_le_mul _ g.1.2 _ a.1.2).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)) n
  refine ((b i).2 ⟨a.1.1,a.2⟩ ⟨g.1.1,g.2⟩ (mul_pos m w) j).trans ?_
  rw [Real.mul_rpow m.le w.le]
  have := L.nn i
  exact (show M*L.size i*(K^α*r^α) = M*K^α*L.size i*r^α by ring).trans_le
    (by gcongr; exact le_add_of_nonneg_left p)

end Uniform

end Ricci5.SliceHeat
