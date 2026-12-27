import Ricci5.KummerAtlasHeatExtend
import Ricci5.KummerAtlasHeatOperator

/-! # From compact chart data to the lower order terms of the inverse -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

def Ready (T α : ℝ) (F : Field) (g : E → E) : Prop :=
  ∃ D : Set Y, Active T F D ∧ IsCompact D ∧ ∀ z ∈ D,
    Local T α F z ∧ ContDiffAt ℝ 1 g z.2

def Good (T α : ℝ) (F : Field) := Ready T α F id

variable {g : E → E} {I : Type*}

theorem Ready.bounded (q : Ready T α F g) (k : Fraction α) :
    ∃ M : ℝ, 0 ≤ M ∧ Bdd (slab T) F M ∧ Osc (slab T) F α M := by
  obtain ⟨D,a,c,l⟩ := q
  obtain ⟨M,p,b⟩ := a.bound c (fun x h => (l x h).1)
  obtain ⟨N,_,w⟩ := a.osc c k (fun x h => (l x h).1)
  exact ⟨_,p.trans (le_max_left M N),b.mono (le_max_left _ _),w.mono (le_max_right _ _)⟩

theorem Ready.transport (q : Ready T α F g) :
    ∃ L, 1 ≤ L ∧ Transport T L F (change g) := by
  obtain ⟨D,a,c,l⟩ := q
  obtain ⟨C,h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f:=g) (c.image continuous_snd) (by
      rintro _ ⟨z,v,rfl⟩
      obtain ⟨L,A,b,o⟩ := (l z v).2.exists_lipschitzOnWith
      exact ⟨L,A,mem_nhdsWithin_of_mem_nhds b,o⟩)
  refine ⟨max 1 C,le_max_left _ _,zero_lt_one.trans_le (le_max_left _ _),fun _ x _ => x,?_⟩
  intro x j u y d v r _ m
  exact change_near (le_max_left _ _) ((h.dist_le_mul _ ⟨y,a.2 y d v,rfl⟩ _
    ⟨x,a.2 x j u,rfl⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)) m

theorem Ready.entry (q : Ready T α F g) (k : Fraction α) (m : I) (o : Dir) :
    ∃ a : Term I T α, degree a.word < 2 ∧ a.timeless ∧
      ∀ U z, a.apply U z = F z * U m (trunc o) (change g z) := by
  obtain ⟨M,p,b,u⟩ := q.bounded k
  obtain ⟨L,c,h⟩ := q.transport
  refine ⟨⟨m,trunc o,(trunc_degree o).le,?_,F,change g,M,M,L,b,u,h,p,p⟩,
    trunc_degree o,⟨fun _ => rfl,c⟩,fun _ _ => rfl⟩
  cases o <;> simp [trunc,dt]

theorem source {F : I → Field} [Finite I] (k : Fraction α) (h : ∀ i, Good T α (F i)) :
    ∃ M, Source T α M (localize T F) := by
  choose m p b v using fun i => Ready.bounded (h i) k
  obtain ⟨N,q⟩ := (finite_range m).bddAbove
  have l (i) : m i ≤ max 0 N := (q (mem_range_self i)).trans (le_max_right _ _)
  exact ⟨_,le_max_left 0 N,fun i => extend_rough k (le_max_left _ _) ((b i).mono (l i))
    ((v i).mono (l i))⟩

end Ricci5.AtlasHeat
