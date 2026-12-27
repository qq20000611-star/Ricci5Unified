import Ricci5.KummerWorldArc

/-! # Transport between arbitrary times as a single-valued relation -/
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

def Link (L : Atlas X U) (s : ℝ) (a : X) (t : ℝ) (b : X) : Prop :=
  ∃ I f, Arc L I f ∧ s ∈ I ∧ t ∈ I ∧ f s = a ∧ f t = b

namespace Link
variable {c : X}

theorem line (m : A ∈ L.tiles) (o : IsOpen I) (d : IsPreconnected I)
    (w : ∀ u ∈ I, (u,x) ∈ A.target) (h : s ∈ I) (k : t ∈ I) :
    Link L s (A.line x s) t (A.line x t) :=
  ⟨I,A.line x,⟨o,d,fun u v => ⟨A,m,x,w u v,.rfl⟩⟩,h,k,rfl,rfl⟩

theorem symm (h : Link L s a t b) : Link L t b s a := by
  obtain ⟨I,f,r,d,v,l,q⟩ := h
  exact ⟨I,f,r,v,d,q,l⟩

variable [T2Space X]

theorem unique (h : Link L s a t b) (k : Link L s a t c) : b = c := by
  obtain ⟨I,f,r,d,v,l,q⟩ := h
  obtain ⟨K,g,r',d',v',l',q'⟩ := k
  exact q.symm.trans ((r.agree r' d d' (l.trans l'.symm) ⟨v,v'⟩).trans q')

theorem trans (h : Link L s a t b) (k : Link L t b u c) : Link L s a u c := by
  classical
  obtain ⟨I,f,r,d,v,l,q⟩ := h
  obtain ⟨K,g,r',v',w,l',q'⟩ := k
  have m := r.agree r' v v' (q.trans l'.symm)
  let F (z : ℝ) := if z ∈ I then f z else g z
  have e : EqOn F f I := fun _ h => ite_eq_left h
  have j : EqOn F g K := fun z h => by
    unfold F
    split
    · exact m ⟨by assumption,h⟩
    · rfl
  refine ⟨I ∪ K,F,⟨r.openSet.union r'.openSet,
    r.connected.union' ⟨t,v,v'⟩ r'.connected,?_⟩,Or.inl d,Or.inr w,(e d).trans l,(j w).trans q'⟩
  rintro z (x|x)
  · exact (r.curve z x).congr (e.eventuallyEq_of_mem (r.openSet.mem_nhds x))
  exact (r'.curve z x).congr (j.eventuallyEq_of_mem (r'.openSet.mem_nhds x))

end Link

end Ricci5.World
