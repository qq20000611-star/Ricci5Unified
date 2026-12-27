import Ricci5.KummerCompactFreezing

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Coefficient families with a small multiplicative amplitude. Local
smoothness on a compact parameter set times a cube suffices to bound the
scaled Hölder norm on every smaller cube. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem bounded_slice {K : Set P} (hK : IsCompact K) (r : ℝ) (f : P × E → ℝ)
    (hs : ∀ z∈K ×ˢ closedBall (0:E) r, ContDiffAt ℝ (⊤ : ℕ∞) f z) :
    ∃ M : ℝ, 0≤M ∧ ∀ p∈K, (∀ x∈closedBall (0:E) r, |f (p,x)|≤M) ∧
      HolderOn (fun x => f (p,x)) (closedBall 0 r) 1 M := by
  have hc := hK.prod (isCompact_closedBall (0:E) r)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f:=f) (fun z hz => (hs z hz).continuousAt.continuousWithinAt)
  have hd : ContinuousOn (fderiv ℝ f) (K ×ˢ closedBall (0:E) r) := fun z hz =>
    ((hs z hz).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn hd
  let M:=max 0 (max A L)
  have leA : A≤M := (le_max_left _ _).trans (le_max_right _ _)
  have leL : L≤M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,le_max_left _ _,?_⟩
  intro p hp
  refine ⟨fun x hx => (hA (p,x) ⟨hp,hx⟩).trans leA,?_⟩
  intro x hx y hy
  have cv : Convex ℝ (({p} : Set P) ×ˢ closedBall (0:E) r) := (convex_singleton p).prod (convex_closedBall _ _)
  have sub : ({p} : Set P) ×ˢ closedBall (0:E) r ⊆ K ×ˢ closedBall 0 r :=
    Set.prod_mono (singleton_subset_iff.mpr hp) (Subset.rfl)
  have H := cv.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hs z (sub hz)).differentiableAt (by simp))
    (fun z hz => (hL z (sub hz)).trans leL)
    (show (p,y)∈({p} : Set P) ×ˢ closedBall (0:E) r from ⟨rfl,hy⟩)
    (show (p,x)∈({p} : Set P) ×ˢ closedBall (0:E) r from ⟨rfl,hx⟩)
  have hn : ‖(p,x)-(p,y)‖=‖x-y‖ := by change max ‖p-p‖ ‖x-y‖=‖x-y‖; simp
  simpa only [Real.norm_eq_abs,hn,Real.rpow_one] using H

theorem compact_profile_bounds {K : Set P} (hK : IsCompact K) (r : ℝ)
    (f : I → I → I → P × E → ℝ)
    (hs : ∀ k j i z, z∈K ×ˢ closedBall (0:E) r → ContDiffAt ℝ (⊤ : ℕ∞) (f k j i) z) :
    ∃ M : ℝ, 0≤M ∧ ∀ p∈K, ∀ k j i, (∀ x∈closedBall (0:E) r, |f k j i (p,x)|≤M) ∧
      HolderOn (fun x => f k j i (p,x)) (closedBall 0 r) 1 M := by
  choose A hA bounds using fun k j i => bounded_slice hK r (f k j i) (hs k j i)
  let M:=∑ k, ∑ j, ∑ i, A k j i
  have leM (k j i : I) : A k j i≤M :=
    ((Finset.single_le_sum (fun n _ => hA k j n) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun n _ => Finset.sum_nonneg fun a _ => hA k n a) (Finset.mem_univ j))).trans
      (Finset.single_le_sum (fun n _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun a _ => hA n d a) (Finset.mem_univ k))
  refine ⟨M,(hA 0 0 0).trans (leM 0 0 0),?_⟩
  intro p hp k j i
  obtain ⟨amp,lip⟩ := bounds k j i p hp
  exact ⟨fun x hx => (amp x hx).trans (leM k j i),fun x hx y hy => (lip x hx y hy).trans
    (mul_le_mul_of_nonneg_right (leM k j i) (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem factored_bounds {a f : Coefficients} {R t M α : ℝ} (hR : 0<R) (ht : 0≤t) (hM : 0≤M)
    (hR' : R≤1/2) (ha : 0<α) (ha' : α≤1)
    (he : ∀ k j i x, x∈closedBall (0:E) R → a k j i x=t*f k j i x)
    (hb : ∀ k j i, (∀ x∈closedBall (0:E) R, |f k j i x|≤M) ∧ HolderOn (f k j i) (closedBall 0 R) 1 M) :
    CoefficientBounds a 0 R α (t*M) := by
  intro k j i
  obtain ⟨amp,lip⟩ := hb k j i
  refine ⟨fun x hx => ?_,?_⟩
  · rw [he _ _ _ x hx,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (amp x hx) ht
  intro x hx y hy
  rw [he _ _ _ x hx,he _ _ _ y hy,←mul_sub,abs_mul,abs_of_nonneg ht]
  have distle : ‖x-y‖≤1 := by
    have a₁ := mem_closedBall_zero_iff.mp hx
    have a₂ := mem_closedBall_zero_iff.mp hy
    linarith [norm_sub_le x y]
  have h := lip x hx y hy
  rw [Real.rpow_one] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (small_power (norm_nonneg _) distle ha ha') hM)
  have powle := Real.rpow_le_one hR.le (show R≤1 by linarith) ha.le
  calc
    _ ≤ 1*(t*(M*‖x-y‖^α)) := mul_le_mul powle (mul_le_mul_of_nonneg_left h' ht)
      (mul_nonneg ht (abs_nonneg _)) (by norm_num)
    _ = _ := by ring

end Ricci5.Kummer.Schauder
