import Ricci5.KummerAveragingEvaluation

/-! # Translating the origin of a spatial heating window -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Tracking

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade Cylinder Metric
variable {I : Type*} {l : Filter I} {T S α r s : ℝ} {z y : Y} {f g : I → Field}
variable {V W X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F F' : I → Y → V} {G : I → Y → W} {v v' : V} {w : W} {u : V → W}

def reset (z y : Y) : Y := (y.1,y.2-z.2)

theorem translated (l : Filter I) (T : ℝ) (z : Y) :
    Tendsto (fun y : I × Y => (y.1,reset z y.2)) (joint l T z) (joint l T (z.1,0)) := by
  have e : Continuous (reset z) := by unfold reset; fun_prop
  have v := (e.continuousWithinAt (s:=slab T) (x:=z)).tendsto_nhdsWithin
    (t:=slab T) (fun _ h => h)
  rw [show reset z z = (z.1,0) by simp [reset]] at v
  exact joint_fst.prodMk (v.comp joint_snd)

theorem contract (z : Y) {a b : Y} (h : Near a b r) : Near (reset z a) (reset z b) r :=
  ⟨by simpa [reset] using h.space,h.time⟩

theorem translate (h : Controlled l T α f (z.1,0)) :
    Controlled l T α (fun n y => f n (reset z y)) z := by
  obtain ⟨D,d,M,j,b⟩ := h
  obtain ⟨A,a,U,u,g⟩ := Filter.mem_prod_iff.mp
    ((translated l T z).eventually (joint_snd.eventually (show ∀ᶠ x in 𝓝[slab T] (z.1,0), x ∈ D from d)))
  refine ⟨U,u,M,j,?_⟩
  filter_upwards [a,b] with i e v
  have r {x} (d : x ∈ U) : reset z x ∈ D := @g (i,x) ⟨e,d⟩
  exact ⟨fun y t => v.1 _ (r t),fun _ m _ d _ p w => v.2 (r m) (r d) p (contract _ w)⟩

omit [NormedSpace ℝ V] in
theorem Track.translate (h : Track l T α F (z.1,0) v) :
    Track l T α (fun n y => F n (reset z y)) z v := by
  obtain ⟨D,d,M,j,b⟩ := h.osc
  obtain ⟨A,a,U,u,g⟩ := Filter.mem_prod_iff.mp
    ((translated l T z).eventually (joint_snd.eventually (show ∀ᶠ x in 𝓝[slab T] (z.1,0), x ∈ D from d)))
  refine ⟨h.limit.comp (translated l T z),U,u,M,j,?_⟩
  filter_upwards [a,b] with i e t
  exact fun _ m _ d _ p w => t _ (@g (i,_) ⟨e,m⟩) _ (@g (i,_) ⟨e,d⟩) _ p (contract _ w)

end Ricci5.Tracking
