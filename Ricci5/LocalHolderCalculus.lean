import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Two-point Hölder bounds on a neighbourhood, stable under smooth changes
of variables and finite products. The domain of each estimate may shrink. -/
noncomputable section
open Function Set Filter Topology Metric
namespace Ricci5.Analysis

variable {X Y Z W : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    [PseudoMetricSpace W] {α : ℝ}

def HolderNear (α : ℝ) (f : X → Y) (x : X) : Prop :=
  ∃ U∈𝓝 x, ∃ C : ℝ, 0≤C ∧ ∀ p∈U, ∀ q∈U, dist (f p) (f q)≤C*dist p q^α

theorem HolderNear.congr {f g : X → Y} {x : X} (hf : HolderNear α f x) (e : g=ᶠ[𝓝 x] f) :
    HolderNear α g x := by
  obtain ⟨U,hU,C,hC,b⟩ := hf
  exact ⟨U∩{y | g y=f y},inter_mem hU e,C,hC,fun p hp q hq => by rw [hp.2,hq.2]; exact b p hp.1 q hq.1⟩

theorem HolderNear.prod {f : X → Y} {g : X → Z} {x : X} (hf : HolderNear α f x) (hg : HolderNear α g x) :
    HolderNear α (fun p => (f p,g p)) x := by
  obtain ⟨U,hU,C,hC,b⟩ := hf
  obtain ⟨V,hV,D,hD,d⟩ := hg
  refine ⟨U∩V,inter_mem hU hV,max C D,hC.trans (le_max_left _ _),fun p hp q hq => ?_⟩
  change max (dist (f p) (f q)) (dist (g p) (g q))≤_
  have nn := Real.rpow_nonneg (dist_nonneg (x:=p) (y:=q)) α
  exact max_le ((b p hp.1 q hq.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) nn))
    ((d p hp.2 q hq.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) nn))

theorem HolderNear.precomp_lipschitz {f : Y → Z} {g : X → Y} {x : X}
    (ha : 0≤α) (hf : HolderNear α f (g x)) (hc : ContinuousAt g x)
    (hg : ∃ k, ∃ S∈𝓝 x, LipschitzOnWith k g S) : HolderNear α (f ∘ g) x := by
  obtain ⟨U,hU,C,hC,b⟩ := hf
  obtain ⟨k,S,hS,d⟩ := hg
  refine ⟨S∩g ⁻¹' U,inter_mem hS (hc.preimage_mem_nhds hU),C*(k:ℝ)^α,by positivity,fun p hp q hq => ?_⟩
  have r := Real.rpow_le_rpow dist_nonneg (d.dist_le_mul p hp.1 q hq.1) ha
  rw [Real.mul_rpow k.coe_nonneg dist_nonneg] at r
  exact (b _ hp.2 _ hq.2).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left r hC)

theorem HolderNear.postcomp_lipschitz {f : Y → Z} {g : X → Y} {x : X}
    (hf : ∃ k, ∃ S∈𝓝 (g x), LipschitzOnWith k f S) (hc : ContinuousAt g x) (hg : HolderNear α g x) :
    HolderNear α (f ∘ g) x := by
  obtain ⟨U,hU,C,hC,b⟩ := hg
  obtain ⟨k,S,hS,d⟩ := hf
  refine ⟨U∩g ⁻¹' S,inter_mem hU (hc.preimage_mem_nhds hS),(k:ℝ)*C,by positivity,fun p hp q hq => ?_⟩
  exact (d.dist_le_mul _ hp.2 _ hq.2).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (b _ hp.1 _ hq.1) k.coe_nonneg)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem holderNear_of_c1 {f : E → F} {x : E} (hf : ContDiffAt ℝ 1 f x) (ha : 0≤α) (h1 : α≤1) :
    HolderNear α f x := by
  obtain ⟨k,U,hU,b⟩ := hf.exists_lipschitzOnWith
  refine ⟨U∩ball x (1/2),inter_mem hU (ball_mem_nhds x (by norm_num)),(k:ℝ),k.coe_nonneg,fun p hp q hq => ?_⟩
  have pd := mem_ball.mp hp.2
  have qd := mem_ball.mp hq.2
  have small : dist p q≤1 := by linarith [dist_triangle_right p q x]
  have d : dist p q≤dist p q^α := by simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg small ha h1
  exact (b.dist_le_mul p hp.1 q hq.1).trans (mul_le_mul_of_nonneg_left d k.coe_nonneg)

end Ricci5.Analysis
