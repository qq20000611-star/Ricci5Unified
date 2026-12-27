import Ricci5.KummerAtlasHeatInverse

/-! # Uniform weighted Hölder bounds on a family of initial time intervals -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

structure Prefixes (ι : Type) (T : ℝ) where
  time : ι → ℝ
  size : ι → ℝ
  mem : ∀ a, time a ∈ Icc 0 T
  nn : ∀ a, 0 ≤ size a

variable {ι : Type} {L : Prefixes ι T} {f g h : ι → Field}

def Uniform (L : Prefixes ι T) (α : ℝ) (f : ι → Field) (z : Y) : Prop :=
  ∃ D ∈ 𝓝[slab T] z, ∃ M : ℝ, 0 ≤ M ∧ ∀ a,
    Bdd (D ∩ slab (L.time a)) (f a) (M*L.size a) ∧
    Osc (D ∩ slab (L.time a)) (f a) α (M*L.size a)

def Global (L : Prefixes ι T) (α : ℝ) (f : ι → Field) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ a, Bdd (slab (L.time a)) (f a) (M*L.size a) ∧
    Osc (slab (L.time a)) (f a) α (M*L.size a)

theorem Prefixes.sub (L : Prefixes ι T) (a : ι) : slab (L.time a) ⊆ slab T :=
  fun _ v => ⟨v.1,v.2.trans (L.mem a).2⟩

theorem Global.uniform (p : Global L α f) (z : Y) : Uniform L α f z := by
  obtain ⟨M,n,b⟩ := p
  exact ⟨_,univ_mem,_,n,fun a => by simpa only [univ_inter] using b a⟩

namespace Uniform

theorem zero (L : Prefixes ι T) (α : ℝ) (z : Y) : Uniform L α (fun _ => 0) z := by
  refine ⟨_,univ_mem,0,le_rfl,fun _ => ⟨fun _ _ => ?_,fun _ _ _ _ _ _ _ => ?_⟩⟩ <;> simp

variable (u : Uniform L α f z) (v : Uniform L α g z)
include u

theorem congr (e : ∀ᶠ y in 𝓝[slab T] z, ∀ a, f a y = g a y) :
    Uniform L α g z := by
  obtain ⟨D,d,M,n,b⟩ := u
  refine ⟨_,inter_mem d (show {y | ∀ a, f a y = g a y} ∈ _ from e),_,n,fun a => ⟨?_,?_⟩⟩
  · intro y h
    rw [← h.1.2 a]
    exact (b a).1 y ⟨h.1.1,h.2⟩
  intro x p y q r j l
  rw [← q.1.2 a,← p.1.2 a]
  exact (b a).2 ⟨p.1.1,p.2⟩ ⟨q.1.1,q.2⟩ j l

theorem add (v : Uniform L α g z) : Uniform L α (fun a y => f a y + g a y) z := by
  obtain ⟨D,d,M,p,b⟩ := u
  obtain ⟨S,k,N,q,c⟩ := v
  refine ⟨_,inter_mem d k,_,add_nonneg p q,fun a => ?_⟩
  have r : D ∩ S ∩ slab (L.time a) ⊆ D ∩ slab (L.time a) := inter_subset_inter_left _ inter_subset_left
  have s : D ∩ S ∩ slab (L.time a) ⊆ S ∩ slab (L.time a) := inter_subset_inter_left _ inter_subset_right
  rw [add_mul]
  exact ⟨((b a).1.restrict r).add ((c a).1.restrict s),((b a).2.restrict r).add ((c a).2.restrict s)⟩

end Uniform

end Ricci5.SliceHeat
