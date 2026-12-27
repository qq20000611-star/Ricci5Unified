import Ricci5.KummerWorldLink

/-! # Compactness gives a common time of transport for all starting points -/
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

theorem Tile.rectangle (h : (t,a) ∈ A.source) :
    ∃ I : Set ℝ, IsOpen I ∧ IsPreconnected I ∧ t ∈ I ∧ ∃ S ∈ 𝓝 a,
      ∀ b ∈ S, ∀ u ∈ I, (u,b) ∈ A.source ∧ ∀ s ∈ I, (s,A.code (u,b)) ∈ A.target := by
  have w := A.openT.mem_nhds (A.maps h)
  change A.target ∈ 𝓝 (t,A.code (t,a)) at w
  rw [nhds_prod_eq] at w
  obtain ⟨J,d,C,c,v⟩ := Filter.mem_prod_iff.mp w
  have r : A.source ∩ A.code ⁻¹' C ∈ 𝓝 (t,a) :=
    inter_mem (A.openS.mem_nhds h) ((A.continuous.continuousAt (A.openS.mem_nhds h)) c)
  rw [nhds_prod_eq] at r
  obtain ⟨K,e,S,l,m⟩ := Filter.mem_prod_iff.mp r
  obtain ⟨ε,p,i⟩ := Metric.mem_nhds_iff.mp (inter_mem d e)
  refine ⟨ball t ε,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,mem_ball_self p,
    S,l,fun b x u y => ?_⟩
  have f := m (show (u,b) ∈ K ×ˢ S from ⟨(i y).2,x⟩)
  exact ⟨f.1,fun s q => v ⟨(i q).1,f.2⟩⟩

theorem Atlas.uniform (L : Atlas X U) (h : t ∈ U) {S : Set X} (k : IsCompact S) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), ∀ a ∈ S, ∃ b, Link L z.1 a z.2 b := by
  apply k.induction_on (p:=fun S => ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), ∀ a ∈ S, ∃ b, Link L z.1 a z.2 b)
  · exact Eventually.of_forall fun _ _ v => v.elim
  · exact fun _ _ w u => u.mono fun _ f a d => f a (w d)
  · intro S V h j
    filter_upwards [h,j] with z v w
    exact fun a r => r.elim (v a) (w a)
  · intro a _
    obtain ⟨A,m,r⟩ := L.covers (t,a) h
    obtain ⟨I,o,c,p,V,b,u⟩ := Tile.rectangle r
    refine ⟨V,mem_nhdsWithin_of_mem_nhds b,?_⟩
    filter_upwards [prod_mem_nhds (o.mem_nhds p) (o.mem_nhds p)] with z w
    intro x l
    obtain ⟨v,e⟩ := u x l _ w.1
    have q := Link.line m o c e w.1 w.2
    rw [show A.line (A.code (z.1,x)) z.1 = x from A.left _ v] at q
    exact ⟨_,q⟩

end Ricci5.World
