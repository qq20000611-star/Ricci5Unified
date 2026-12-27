import Ricci5.KummerPunctureExclude

/-! # Compactness on the periodic region away from the sixteen exceptional axes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Puncture

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder Outer
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

open AtlasHeat
variable {n m : ℕ} {c d a : ℝ}

variable {p : Ultrafilter I} {β : ℝ}

open A6.Time
variable {A : E ≃L[ℝ] E} {L : Cover} {l₀ r₀ : ℝ}

def exterior (L : Cover) (T : ℝ) := {z : Y | z.1 ∈ Ioo 0 T ∧ 0 < L.radius.ρ z.2}

structure Exterior (p : Ultrafilter I) (α T : ℝ) (L : Cover) (f : I → Field) : Prop where
  bound : ∀ z ∈ exterior L T, Bound p α f z
  initial : ∀ x, 0 < L.radius.ρ x → Controlled p 1 α f (0,x) ∧
    ∀ᶠ i in p, f i (0,x) = 0
  periodic : ∀ v ∈ L.Λ, ∀ z : Y, z.1 ∈ Ico 0 T → ∀ᶠ i in p, f i (z.1,z.2+v) = f i z
  weight : ∃ M ≥ 0, ∀ z ∈ exterior L T, ∀ᶠ i in p, |f i z| * L.radius.ρ z.2 ≤ M

namespace Exterior
variable (k : Fraction α) (data : Exterior p α T L f)
include k data

theorem regular (h : z ∈ exterior L T) : Regular (limit p f) z :=
  ((data.bound z h).converges k).regular

omit k in
theorem zero (a : 0 < L.radius.ρ x) : limit p f (0,x) = 0 := by
  obtain ⟨c,j⟩ := data.initial x a
  exact tendsto_nhds_unique ((c.point (by norm_num [slab])).congr' j) tendsto_const_nhds

theorem start (a : 0 < L.radius.ρ x) : ContinuousWithinAt (limit p f) (slab s) (0,x) := by
  apply ((data.initial x a).1.local_limit.cont k).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuousAt_fst (gt_mem_nhds (by simp : ((0,x) : Y).1 < (1:ℝ))))] with y e t
  exact ⟨e.1,le_of_lt t⟩

theorem border (u : s < T) : ∃ M, Border L s M (limit p f) := by
  obtain ⟨M,m,v⟩ := data.weight
  refine ⟨M,fun b l y t => ?_,fun y t => ?_,fun y t a => ?_,fun x h => data.zero h⟩
  · exact congrArg Filter.lim (Filter.map_congr (data.periodic b l y ⟨t.1,t.2.trans_lt u⟩))
  · by_cases a : 0 < L.radius.ρ y.2
    · rcases t.1.eq_or_lt with e|e
      · have j : limit p f y = 0 := by simpa [e] using data.zero a
        simpa [j] using m
      have g : y ∈ exterior L T := ⟨⟨e,t.2.trans_lt u⟩,a⟩
      exact le_of_tendsto ((((data.bound _ g).converges k).value.abs).mul_const _) (v y g)
    exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (not_lt.mp a)).trans m
  rcases t.1.eq_or_lt with e|e
  · simpa [e] using data.start k (s:=s) a
  exact (data.regular k ⟨⟨e,t.2.trans_lt u⟩,a⟩).value.continuousWithinAt

end Exterior

end Ricci5.Puncture
