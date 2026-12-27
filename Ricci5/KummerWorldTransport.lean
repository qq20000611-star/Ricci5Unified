import Ricci5.KummerWorldUniform

/-! # Extension through every interior time and the bijective propagator -/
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

variable [CompactSpace X] [T2Space X]

theorem Atlas.across (L : Atlas X U) (c : IsPreconnected U) (hs : s ∈ U) (ht : t ∈ U)
    (a : X) : ∃ b, Link L s a t b := by
  let M := {u | ∃ b, Link L s a u b}
  have o : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨b,I,f,r,d,v,l,q⟩
    exact mem_of_superset (r.openSet.mem_nhds v) fun z w => ⟨f z,I,f,r,d,w,l,rfl⟩
  have j : s ∈ M := L.uniform hs isCompact_univ |>.self_of_nhds a (mem_univ _)
  have e : closure M ∩ U ⊆ M := by
    rintro u ⟨h,m⟩
    have k : ContinuousAt (fun v : ℝ => (v,u)) u := by fun_prop
    obtain ⟨v,x,d⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
      (k.eventually (L.uniform m isCompact_univ))).exists
    obtain ⟨b,l⟩ := x
    obtain ⟨a',f⟩ := d b (mem_univ _)
    exact ⟨a',l.trans f⟩
  exact c.subset_of_closure_inter_subset o ⟨s,hs,j⟩ e ht

structure Strip (X : Type*) [TopologicalSpace X] (U : Set ℝ) extends Atlas X U where
  openSet : IsOpen U
  connected : IsPreconnected U

namespace Strip
variable (D : Strip X U)

omit [CompactSpace X] [T2Space X] in
theorem some_time (h : Link D.toAtlas s a t b) : ∃ b, Link D.toAtlas s a t b := ⟨b,h⟩

open Classical in
def go (s t : ℝ) (a : X) :=
  if e : ∃ b, Link D.toAtlas s a t b then e.choose else a

omit [CompactSpace X] in
theorem realizes (h : Link D.toAtlas s a t b) : D.go s t a = b := by
  rw [go,dite_eq_left (D.some_time h)]
  exact (D.some_time h).choose_spec.unique h

theorem link (hs : s ∈ U) (ht : t ∈ U) (a : X) :
    Link D.toAtlas s a t (D.go s t a) := by
  obtain ⟨b,r⟩ := D.toAtlas.across D.connected hs ht a
  rwa [D.realizes r]

theorem self (h : t ∈ U) (a : X) : D.go t t a = a := by
  obtain ⟨I,f,r,m,_,l,_⟩ := D.link h h a
  exact D.realizes ⟨I,f,r,m,m,l,l⟩

theorem comp (hs : s ∈ U) (ht : t ∈ U) (hu : u ∈ U) (a : X) :
    D.go t u (D.go s t a) = D.go s u a :=
  D.realizes ((D.link hs ht a).symm.trans (D.link hs hu a))

theorem inverse (hs : s ∈ U) (ht : t ∈ U) (a : X) :
    D.go t s (D.go s t a) = a := D.realizes (D.link hs ht a).symm

end Strip

end Ricci5.World
