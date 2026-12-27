import Ricci5.KummerWorldWindow

/-! # Spatial germs remain smooth and locally invertible throughout the strip -/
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

variable [CompactSpace X] [T2Space X]

theorem Admits.local_eq (hs : s ∈ U) (ht : t ∈ U) (D : Strip X U)
    (σ : Space5 → X) (x : Space5) :
    ∀ᶠ u in 𝓝 t, Admits D s σ x u ↔ Admits D s σ x t := by
  obtain ⟨A,m,q⟩ := D.covers (t,D.go s t (σ x)) ht
  let b := A.code (t,D.go s t (σ x))
  obtain ⟨I,V,w,i,h⟩ := window (A:=A) (x:=b) D ht (A.maps q)
  filter_upwards [w.openTime.mem_nhds i] with u j
  have a : D.go s t (σ x) = A.line b t := (A.left _ q).symm
  have e : D.go s u (σ x) = A.line b u := by
    rw [←D.comp hs ht (w.range j),a,w.move m i j h]
  have d : (u,D.go s u (σ x)) ∈ A.source := by rw [e]; exact A.reads (w.safe (show (u,b) ∈ I ×ˢ V from ⟨j,h⟩))
  constructor
  · rintro ⟨B,P,r⟩
    have v := r.change m d
    refine ⟨A,_,w.forward v hs j i ?_⟩
    rw [←v.writes,e,show A.code (u,A.line b u) = b from A.right _ (w.safe (show (u,b) ∈ I ×ˢ V from ⟨j,h⟩))]
    exact h
  rintro ⟨B,P,r⟩
  have v := r.change m q
  refine ⟨A,_,w.forward v hs i j ?_⟩
  rw [←v.writes]
  exact h

theorem Admits.propagate (r : Admits D s σ x s) (hs : s ∈ U) (ht : t ∈ U) :
    Admits D s σ x t := by
  let M := {u | u ∈ U ∧ Admits D s σ x u}
  have o : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    rintro u ⟨q,v⟩
    filter_upwards [D.openSet.mem_nhds q,local_eq hs q D σ x] with y h e
    exact ⟨h,e.mpr v⟩
  have c : closure M ∩ U ⊆ M := by
    rintro u ⟨w,h⟩
    obtain ⟨v,j,q⟩ := ((mem_closure_iff_frequently.mp w).and_eventually (local_eq hs h D σ x)).exists
    exact ⟨h,q.mp j.2⟩
  exact (D.connected.subset_of_closure_inter_subset o ⟨s,hs,hs,r⟩ c ht).2

theorem initial (h : s ∈ U) (m : A ∈ D.tiles) (a : ContDiffAt ℝ ∞ P x)
    (j : IsUnit (jac P x).det)
    (e : ∀ᶠ y in 𝓝 x, (s,σ y) ∈ A.source ∧ A.code (s,σ y) = P y) :
    Admits D s σ x s := by
  refine ⟨A,P,m,a,j,?_⟩
  filter_upwards [e] with y w
  rw [D.self h,←w.2]
  exact ⟨A.maps w.1,(A.inv w.1).symm⟩

end Ricci5.World
