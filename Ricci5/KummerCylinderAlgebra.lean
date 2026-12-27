import Ricci5.KummerCylinderGerm

/-! # An ideal of functions small in the local parabolic Hölder norm -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

theorem Decays.congr (p : Decays l T α f z)
    (e : ∀ᶠ v in joint l T z, f v.1 v.2 = g v.1 v.2) : Decays l T α g z := by
  obtain ⟨A,a,S,s,b⟩ := Filter.mem_prod_iff.mp e
  have j (n) (r : n ∈ A) (y) (m : y ∈ S) : f n y = g n y :=
    b (show (n,y) ∈ A ×ˢ S from ⟨r,m⟩)
  constructor
  · obtain ⟨D,d,u⟩ := p.fade
    refine ⟨_,inter_mem s d,fun ε h => ?_⟩
    filter_upwards [a,u ε h] with n r q y m
    rw [←j n r y m.1]
    exact q _ m.2
  intro ε h
  obtain ⟨D,d,u⟩ := p.flat ε h
  refine ⟨_,inter_mem s d,?_⟩
  filter_upwards [a,u] with n r q x m y v t i w
  rw [←j n r x m.1,←j n r y v.1]
  exact q m.2 v.2 i w

theorem Decays.add (p : Decays l T α f z) (q : Decays l T α g z) :
    Decays l T α (fun n y => f n y + g n y) z := by
  constructor
  · obtain ⟨D,d,u⟩ := p.fade
    obtain ⟨S,s,v⟩ := q.fade
    refine ⟨_,inter_mem d s,fun ε h => ?_⟩
    have t := half_pos h
    filter_upwards [u _ t,v _ t] with n a b
    exact ((a.restrict inter_subset_left).add (b.restrict inter_subset_right)).mono (le_of_eq (add_halves _))
  intro ε e
  have t := half_pos e
  obtain ⟨D,d,u⟩ := p.flat _ t
  obtain ⟨S,s,v⟩ := q.flat _ t
  refine ⟨_,inter_mem d s,?_⟩
  filter_upwards [u,v] with n a b
  exact ((a.restrict inter_subset_left).add (b.restrict inter_subset_right)).mono (le_of_eq (add_halves _))

theorem Decays.sub (p : Decays l T α f z) (q : Decays l T α g z) :
    Decays l T α (fun n y => f n y - g n y) z := by
  constructor
  · obtain ⟨D,d,u⟩ := p.fade
    obtain ⟨S,s,v⟩ := q.fade
    refine ⟨_,inter_mem d s,fun ε h => ?_⟩
    have t := half_pos h
    filter_upwards [u _ t,v _ t] with n a b
    exact ((a.restrict inter_subset_left).sub (b.restrict inter_subset_right)).mono (le_of_eq (add_halves _))
  intro ε e
  have t := half_pos e
  obtain ⟨D,d,u⟩ := p.flat _ t
  obtain ⟨S,s,v⟩ := q.flat _ t
  refine ⟨_,inter_mem d s,?_⟩
  filter_upwards [u,v] with n a b
  exact ((a.restrict inter_subset_left).sub (b.restrict inter_subset_right)).mono (le_of_eq (add_halves _))

theorem Decays.total {J : Type*} [Fintype J] {u : J → I → Field}
    (p : ∀ j, Decays l T α (u j) z) :
    Decays l T α (fun n y => ∑ j, u j n y) z := by
  classical
  suffices ∀ s : Finset J, Decays l T α (fun n y => ∑ j ∈ s, u j n y) z from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (p i).add ih

end Ricci5.Cylinder
