import Ricci5.KummerWorldRepresentation

/-! # One spatial parametrization works throughout a small open time interval -/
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

variable {D : Strip X U} {σ : Space5 → X} {P Q : Space5 → Space5}

structure Window (U : Set ℝ) (A : Tile X) (I : Set ℝ) (V : Set Space5) : Prop where
  openTime : IsOpen I
  interval : IsPreconnected I
  range : I ⊆ U
  openSpace : IsOpen V
  safe : I ×ˢ V ⊆ A.target

variable {V : Set Space5}

theorem window (D : Strip X U) (h : t ∈ U) (u : (t,x) ∈ A.target) :
    ∃ I V, Window U A I V ∧ t ∈ I ∧ x ∈ V := by
  have s := A.openT.mem_nhds u
  rw [nhds_prod_eq] at s
  obtain ⟨J,l,S,p,r⟩ := Filter.mem_prod_iff.mp s
  obtain ⟨ε,b,d⟩ := Metric.mem_nhds_iff.mp (inter_mem l (D.openSet.mem_nhds h))
  obtain ⟨V,v,o,m⟩ := _root_.mem_nhds_iff.mp p
  exact ⟨ball t ε,V,⟨Metric.isOpen_ball,(convex_ball _ _).isPreconnected,
    d.trans inter_subset_right,o,(Set.prod_mono (d.trans inter_subset_left) v).trans r⟩,
    mem_ball_self b,m⟩

variable [CompactSpace X] [T2Space X]

omit [CompactSpace X] in
theorem Window.move (m : A ∈ D.tiles) (w : Window U A I V) (i : t ∈ I) (j : u ∈ I)
    (d : x ∈ V) : D.go t u (A.line x t) = A.line x u :=
  D.realizes (Link.line m w.openTime w.interval (fun _ h => w.safe ⟨h,d⟩) i j)

theorem Window.forward (w : Window U A I V) (r : Represents D s σ x t A P)
    (hs : s ∈ U) (i : t ∈ I) (j : u ∈ I) (d : P x ∈ V) :
    Represents D s σ x u A P := by
  refine ⟨r.member,r.smooth,r.unit,?_⟩
  filter_upwards [r.germ,r.smooth.continuousAt.eventually (w.openSpace.mem_nhds d)] with y l v
  refine ⟨w.safe ⟨j,v⟩,Prod.ext rfl ?_⟩
  change D.go s u (σ y) = A.line (P y) u
  have e : D.go s t (σ y) = A.line (P y) t := congrArg Prod.snd l.2
  rw [←D.comp hs (w.range i) (w.range j),e,w.move r.member i j v]

theorem Represents.joint (r : Represents D s σ x t A P) (hs : s ∈ U) (ht : t ∈ U) :
    ∀ᶠ z : Z in 𝓝 (t,x), (z.1,P z.2) ∈ A.target ∧
      (z.1,D.go s z.1 (σ z.2)) = A.point (z.1,P z.2) := by
  obtain ⟨I,V,w,i,h⟩ := window D ht r.here
  have a := r.germ.and (r.smooth.continuousAt.eventually (w.openSpace.mem_nhds h))
  filter_upwards [prod_mem_nhds (w.openTime.mem_nhds i) a] with z l
  refine ⟨w.safe ⟨l.1,l.2.2⟩,Prod.ext rfl ?_⟩
  change D.go s z.1 (σ z.2) = A.line (P z.2) z.1
  have e : D.go s t (σ z.2) = A.line (P z.2) t := congrArg Prod.snd l.2.1.2
  rw [←D.comp hs (w.range i) (w.range l.1),e,w.move r.member i l.1 l.2.2]

end Ricci5.World
