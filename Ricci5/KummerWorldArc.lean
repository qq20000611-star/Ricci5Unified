import Ricci5.KummerWorldLine

/-! # Uniqueness and gluing of horizontal lifts over overlapping open intervals -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

open Metric
variable {f g : ℝ → X} {L : Atlas X U} {I K : Set ℝ}

theorem Horizontal.unique (p : Horizontal L f t) (q : Horizontal L g t) (h : f t = g t) :
    f =ᶠ[𝓝 t] g := by
  obtain ⟨A,m,x,d,e⟩ := p
  have a : (t,g t) ∈ A.source := by
    rw [←h,e.eq_of_nhds]
    exact A.reads d
  have r := q.in_tile m a
  rw [←h,e.eq_of_nhds,show A.code (t,A.line x t) = x from A.right _ d] at r
  exact e.trans r.symm

structure Arc (L : Atlas X U) (I : Set ℝ) (f : ℝ → X) : Prop where
  openSet : IsOpen I
  connected : IsPreconnected I
  curve : ∀ t ∈ I, Horizontal L f t

theorem Arc.agree [T2Space X] (p : Arc L I f) (q : Arc L K g) (i : t ∈ I) (k : t ∈ K)
    (h : f t = g t) : EqOn f g (I ∩ K) := by
  let E := {u | u ∈ I ∩ K ∧ f u = g u}
  have d : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨⟨a,b⟩,v⟩
    exact inter_mem ((p.openSet.inter q.openSet).mem_nhds ⟨a,b⟩)
      ((p.curve u a).unique (q.curve u b) v)
  have c : IsPreconnected (I ∩ K) :=
    (p.connected.ordConnected.inter q.connected.ordConnected).isPreconnected
  have r : closure E ∩ (I ∩ K) ⊆ E := by
    rintro u ⟨l,a,b⟩
    refine ⟨⟨a,b⟩,?_⟩
    have w := (p.curve u a).continuous.prodMk (q.curve u b).continuous
    by_contra m
    have v : ∀ᶠ x in 𝓝 u, f x ≠ g x := w (isClosed_diagonal.isOpen_compl.mem_nhds m)
    exact (mem_closure_iff_frequently.mp l) (v.mono fun x u h => u h.2)
  exact fun _ hu => (c.subset_of_closure_inter_subset d ⟨t,⟨i,k⟩,⟨i,k⟩,h⟩ r hu).2

end Ricci5.World
