import Ricci5.KummerLensStrong

/-! # Parabolic controls for smooth spatial profiles with a moving parameter -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Lens

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

variable {m : I → Map} {w : Y}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : I → P} {b : P}
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def track (a : I → P) (v : I × Y) := (a v.1,v.2.2)
def staticField (a : I → P) (H : P → E → ℝ) (n : I) (y : Y) := H (a n) y.2

omit [NormedSpace ℝ P] in
theorem tracked (T : ℝ) (z : Y) (e : Tendsto a l (𝓝 b)) :
    Tendsto (track a) (joint l T z) (𝓝 (b,z.2)) :=
  (e.comp joint_fst).prodMk_nhds (continuousAt_snd.tendsto.comp
    (joint_snd.mono_right nhdsWithin_le_nhds))

theorem track_lip {H : P → E → Q} (T : ℝ) (e : Tendsto a l (𝓝 b))
    (h : ContDiffAt ℝ 1 (Function.uncurry H) (b,z.2)) :
    ∃ D ∈ 𝓝[slab T] z, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in l, ∀ y ∈ D, ∀ w ∈ D,
      dist (H (a n) y.2) (H (a n) w.2) ≤ M * dist y.2 w.2 := by
  obtain ⟨K,A,d,r⟩ := h.exists_lipschitzOnWith
  obtain ⟨B,u,D,p,v⟩ := Filter.mem_prod_iff.mp ((tracked T z e).eventually d)
  refine ⟨D,p,K,by positivity,?_⟩
  filter_upwards [u] with n i y j w k
  have l := r.dist_le_mul (a n,y.2) (@v (n,y) ⟨i,j⟩) (a n,w.2) (@v (n,w) ⟨i,k⟩)
  simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg),Function.uncurry] using l

variable {H : P → E → ℝ}

theorem static_control (T : ℝ) (e : Tendsto a l (𝓝 b))
    (h : ContDiffAt ℝ 1 (Function.uncurry H) (b,z.2)) :
    Controlled l T 1 (staticField a H) z := by
  obtain ⟨D,d,K,r,u⟩ := track_lip T e h
  obtain ⟨M,p,g⟩ := ((eventually_gt_atTop (0:ℝ)).and (joint_cell
    ((h.continuousAt.tendsto.comp (tracked T z e)).abs.eventually
      (gt_mem_nhds (lt_add_one _))))).exists
  let L := |H b z.2| + 1
  refine ⟨_,inter_mem d (cell_mem p),L+K,by unfold L; positivity,?_⟩
  filter_upwards [u,g] with n t m
  refine ⟨fun y j => (le_of_lt (m y j.2)).trans (le_add_of_nonneg_right r),?_⟩
  intro x i y j s k q
  rw [Real.rpow_one,←Real.dist_eq]
  apply (t _ j.1 _ i.1).trans
  rw [dist_eq_norm]
  exact mul_le_mul (le_add_of_nonneg_left (by unfold L; positivity)) q.space
    (norm_nonneg _) (by unfold L; positivity)

end Ricci5.Lens
