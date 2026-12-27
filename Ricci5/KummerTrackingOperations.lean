import Ricci5.KummerTrackingJoint

/-! # Stability under chart operations and smooth changes of parameters -/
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

namespace Track

theorem comp (a : Track l T α F z v) (d : ContDiffAt ℝ 1 u v) :
    Track l T α (fun n y => u (F n y)) z (u v) := by
  refine ⟨d.continuousAt.tendsto.comp a.limit,?_⟩
  obtain ⟨K,S,m,g⟩ := d.exists_lipschitzOnWith
  obtain ⟨A,f,B,q,b⟩ := Filter.mem_prod_iff.mp (a.limit.eventually m)
  obtain ⟨D,j,C,c,e⟩ := a.osc
  refine ⟨D ∩ B,inter_mem j q,K*C,by positivity,?_⟩
  filter_upwards [e,f] with n e h
  intro x i y w r v l
  exact (g.dist_le_mul _ (@b (n,y) ⟨h,w.2⟩) _ (@b (n,x) ⟨h,i.2⟩)).trans
    ((mul_le_mul_of_nonneg_left (e _ i.1 _ w.1 _ v l) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem prod (a : Track l T α F z v) (b : Track l T α G z w) :
    Track l T α (fun n y => (F n y,G n y)) z (v,w) := by
  refine ⟨a.limit.prodMk_nhds b.limit,?_⟩
  obtain ⟨D,m,C,c,e⟩ := a.osc
  obtain ⟨D',m',C',c',e'⟩ := b.osc
  refine ⟨_,inter_mem m m',C+C',by positivity,?_⟩
  filter_upwards [e,e'] with n e e'
  intro x h y j r v w
  rw [Prod.dist_eq,add_mul]
  exact max_le ((e _ h.1 _ j.1 _ v w).trans (le_add_of_nonneg_right (by positivity)))
    ((e' _ h.2 _ j.2 _ v w).trans (le_add_of_nonneg_left (by positivity)))

omit [NormedSpace ℝ V] in
theorem congr (a : Track l T α F z v)
    (e : ∀ᶠ x in joint l T z, F x.1 x.2 = F' x.1 x.2) (j : v = v') :
    Track l T α F' z v' := by
  subst v'
  refine ⟨a.limit.congr' e,?_⟩
  obtain ⟨A,m,B,q,h⟩ := Filter.mem_prod_iff.mp e
  obtain ⟨D,i,C,c,k⟩ := a.osc
  refine ⟨_,inter_mem i q,C,c,?_⟩
  filter_upwards [m,k] with n w d
  intro x f y g r t l
  rw [←show F n x = F' n x from @h (n,x) ⟨w,f.2⟩,←show F n y = F' n y from @h (n,y) ⟨w,g.2⟩]
  exact d _ f.1 _ g.1 _ t l

end Track

end Ricci5.Tracking
