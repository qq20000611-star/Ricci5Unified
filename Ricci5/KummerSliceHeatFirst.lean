import Ricci5.KummerSliceHeatCompact

/-! # Uniform value and differential in product charts -/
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

structure FirstOrder (L : Prefixes ι T) (α : ℝ) (f : ι → Field) (z : Y) : Prop where
  near : ∀ᶠ y in 𝓝[slab T] z, ∀ a, SpatialAt (f a) y
  value : Uniform L α f z
  space : ∀ i, Uniform L α (fun a => ds i (f a)) z

namespace FirstOrder

theorem zero (L : Prefixes ι T) (α : ℝ) (z : Y) : FirstOrder L α (fun _ => 0) z :=
  ⟨Eventually.of_forall fun _ _ => differentiableAt_const _,Uniform.zero _ _ _,
    fun i => by simp only [ds_zero]; exact Uniform.zero _ _ _⟩

variable (u : FirstOrder L α f z)
include u

theorem congr (e : ∀ᶠ y in 𝓝[slab T] z, ∀ a, f a y = g a y) :
    FirstOrder L α g z := by
  have b : ∀ᶠ y in 𝓝[slab T] z, ∀ a, slice (f a) y.1 =ᶠ[𝓝 y.2] slice (g a) y.1 := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr e,self_mem_nhdsWithin] with y h m
    have c : ContinuousAt (fun x => (y.1,x)) y.2 := continuousAt_const.prodMk_nhds continuousAt_id
    have j : Tendsto (fun x => (y.1,x)) (𝓝 y.2) (𝓝[slab T] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨c,Eventually.of_forall fun _ => m⟩
    exact fun a => (j.eventually h).mono fun _ q => q a
  refine ⟨?_,u.value.congr e,fun i => (u.space i).congr ?_⟩
  · filter_upwards [b,u.near] with y d v using fun a => (v a).congr_of_eventuallyEq (d a).symm
  filter_upwards [b] with y d using fun a => by rw [ds,ds,(d a).fderiv_eq]

theorem add (v : FirstOrder L α g z) : FirstOrder L α (fun a y => f a y + g a y) z := by
  refine ⟨?_,u.value.add v.value,fun i => ((u.space i).add (v.space i)).congr ?_⟩
  · filter_upwards [u.near,v.near] with y p q using fun a => DifferentiableAt.add (p a) (q a)
  filter_upwards [u.near,v.near] with y p q using fun a => (dx_add (p a) (q a) i).symm

theorem mul (v : First T α F z) : FirstOrder L α (fun a y => F y * f a y) z := by
  refine ⟨?_,u.value.mul v.zero,fun i => ((u.value.mul (v.one i)).add
    ((u.space i).mul v.zero)).congr ?_⟩
  · filter_upwards [u.near,v.near] with y p q using fun a => DifferentiableAt.mul q (p a)
  filter_upwards [u.near,v.near] with y p q using fun a => (dx_mul q (p a) i).symm

omit u in
theorem total {J : Type*} [Fintype J] {v : J → ι → Field} (p : ∀ j, FirstOrder L α (v j) z) :
    FirstOrder L α (fun a y => ∑ j, v j a y) z := by
  classical
  suffices ∀ s : Finset J, FirstOrder L α (fun a y => ∑ j ∈ s, v j a y) z from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using! (zero L α z)
  | insert i s r ih =>
    simp only [Finset.sum_insert r]
    exact (p i).add ih

end FirstOrder

end Ricci5.SliceHeat
