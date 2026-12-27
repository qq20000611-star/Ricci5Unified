import Ricci5.KummerVariableInterior
import Ricci5.KummerComplexHodgeRows

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform coefficient freezing on a compact set of chart centers. Both
the radius and the Schauder constant are chosen before the center and the
local one-form. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem principal_comp_smooth {H : P → Fin 2 → Fin 2 → ℂ}
    (hH : ∀ m b, ContDiff ℝ (⊤ : ℕ∞) (fun x => H x m b)) (k j i : I) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ComplexChart.principal (H x) k j i) := by
  unfold ComplexChart.principal ComplexChart.difference
  have re_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have im_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  split_ifs <;> fun_prop (disch := apply hH)

private theorem slice_lipschitz {K : Set P} (hK : IsCompact K) (f : P × E → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ L : ℝ, 0≤L ∧ ∀ p∈K, HolderOn (fun x => f (p,x)) (closedBall 0 1) 1 L := by
  obtain ⟨M,hM⟩ := (hK.prod (isCompact_closedBall (0:E) 1)).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 0 M,le_max_left _ _,fun p hp x hx y hy => ?_⟩
  have hc : Convex ℝ (({p} : Set P) ×ˢ closedBall (0:E) 1) :=
    (convex_singleton p).prod (convex_closedBall _ _)
  have bound (z : P × E) (hz : z∈({p} : Set P) ×ˢ closedBall (0:E) 1) : ‖fderiv ℝ f z‖≤M :=
    hM z ⟨(mem_singleton_iff.mp hz.1).symm ▸ hp,hz.2⟩
  have H := hc.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf.differentiable (by simp) z) bound
    (show (p,y)∈({p} : Set P) ×ˢ closedBall (0:E) 1 from ⟨rfl,hy⟩)
    (show (p,x)∈({p} : Set P) ×ˢ closedBall (0:E) 1 from ⟨rfl,hx⟩)
  have hn : ‖(p,x)-(p,y)‖=‖x-y‖ := by
    change max ‖p-p‖ ‖x-y‖=‖x-y‖
    simp
  rw [hn] at H
  rw [Real.rpow_one]
  exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem compact_frozen_interior {K : Set P} (hK : IsCompact K) (b : P → Coefficients)
    (hs : ∀ k j i, ContDiff ℝ (⊤ : ℕ∞) (fun z : P × E => b z.1 k j i z.2))
    (hz : ∀ p∈K, ∀ k j i, b p k j i 0=0) {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ p∈K, ∀ (O : Set E) (u : I → E → ℝ) {R U J : ℝ},
      0<R → R≤r → 0≤U → 0≤J → IsOpen O → closedBall (0:E) R⊆O →
      (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (u j) O) →
      (∀ j x, x∈closedBall (0:E) R → |u j x|≤U) →
      (∀ k, HolderOn (chartVariableRows (b p) u k) (closedBall 0 R) α J) →
      ∀ j i, ScaledBounds (chartGrad u j i) (closedBall 0 (R/2)) R α (C*(U+R^(1+α)*J)) := by
  obtain ⟨θ,C,hθ,hC,est⟩ := frozen_interior ha ha'
  choose M hm lip using fun k j i : I => slice_lipschitz hK _ (hs k j i)
  let L:=∑ k, ∑ j, ∑ i, M k j i
  have leL (k j i : I) : M k j i≤L :=
    ((Finset.single_le_sum (fun n _ => hm k j n) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun n _ => Finset.sum_nonneg fun a _ => hm k n a) (Finset.mem_univ j))).trans
      (Finset.single_le_sum (fun n _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun a _ => hm n d a) (Finset.mem_univ k))
  have hL : 0≤L := (hm 0 0 0).trans (leL 0 0 0)
  have h1 : 0<1+L := by linarith
  refine ⟨min 1 (θ/(1+L)),C,lt_min (by norm_num) (div_pos hθ h1),hC,?_⟩
  intro p hp O u R U J hR hr hU hJ ho hsub hreg hu hj
  have inc : closedBall (0:E) R ⊆ closedBall 0 1 := closedBall_subset_closedBall (hr.trans (min_le_left _ _))
  have hsmall := (le_div_iff₀ h1).mp (hr.trans (min_le_right _ _))
  apply est O 0 (b p) u hR hL (by nlinarith) (hz p hp) _ hU hJ ho hsub hreg hu hj
  exact fun k j i x hx y hy => (lip k j i p hp x (inc hx) y (inc hy)).trans
    (mul_le_mul_of_nonneg_right (leL k j i) (Real.rpow_nonneg (norm_nonneg _) _))

end Ricci5.Kummer.Schauder
