import Ricci5.KummerForcingNorm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On a compact set of parameters and physical locations, first derivative
bounds give a simultaneous value and Hölder bound on every slice cube. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Concentration
open Schauder

def CubeBound (f : E → ℝ) (h α A : ℝ) : Prop :=
  (∀ x∈closedBall (0:E) h, |f x|≤A) ∧ HolderOn f (closedBall 0 h) α A

theorem CubeBound.mono {f h α A B} (H : CubeBound f h α A) (ab : A≤B) : CubeBound f h α B :=
  ⟨fun x hx => (H.1 x hx).trans ab,fun x hx y hy => (H.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right ab (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem CubeBound.congr {f g h α A} (H : CubeBound f h α A) (eqn : EqOn f g (closedBall 0 h)) :
    CubeBound g h α A :=
  ⟨fun x hx => eqn hx ▸ H.1 x hx,fun x hx y hy => by rw [←eqn hx,←eqn hy]; exact H.2 x hx y hy⟩

theorem compact_cube_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set (V × E)} (hK : IsCompact K) {f : V × E → ℝ}
    (smooth : ∀ z∈K, ContDiffAt ℝ (⊤ : ℕ∞) f z) {α : ℝ} (hα : α≤1) :
    ∃ B : ℝ, 0≤B ∧ ∀ p h, h≤1 → (∀ x∈closedBall (0:E) h, (p,x)∈K) →
      CubeBound (fun x => f (p,x)) h α B := by
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (f:=f)
    (fun z hz => (smooth z hz).continuousAt.continuousWithinAt)
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (f:=fderiv ℝ f)
    (fun z hz => ((smooth z hz).fderiv_right (m:= (⊤ : ℕ∞)) (by simp)).continuousAt.continuousWithinAt)
  let L := max D 0
  let B := max (max A 0) (L*(2:ℝ)^(1-α))
  have hn : 0≤L := le_max_right _ _
  refine ⟨B,(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro p h h1 inc
  refine ⟨fun x hx => (hA (p,x) (inc x hx)).trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro x hx y hy
  let T := ({p} : Set V) ×ˢ closedBall (0:E) h
  have sub : T⊆K := by rintro ⟨q,z⟩ ⟨eq,hz⟩; exact (show q=p from eq) ▸ inc z hz
  have cv : Convex ℝ T := (convex_singleton p).prod (convex_closedBall 0 h)
  have m := cv.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (smooth z (sub hz)).differentiableAt (by simp))
    (fun z hz => (hD z (sub hz)).trans (le_max_left _ _ : D≤L))
    (show (p,y)∈T from ⟨rfl,hy⟩) (show (p,x)∈T from ⟨rfl,hx⟩)
  have lip : |f (p,x)-f (p,y)|≤L*‖x-y‖ := by simpa [Prod.norm_def] using m
  have range : ‖x-y‖≤2 := (norm_sub_le x y).trans (by linarith [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hy])
  have power : ‖x-y‖=‖x-y‖^(1-α)*‖x-y‖^α := by
    rw [←Real.rpow_add' (norm_nonneg _) (by ring_nf; norm_num : 1-α+α≠0),sub_add_cancel,Real.rpow_one]
  calc
    _ ≤ L*‖x-y‖ := lip
    _ = L*(‖x-y‖^(1-α)*‖x-y‖^α) := congrArg (fun s => L*s) power
    _ = L*(‖x-y‖^(1-α))*‖x-y‖^α := (mul_assoc ..).symm
    _ ≤ (L*(2:ℝ)^(1-α))*‖x-y‖^α := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) range (sub_nonneg.mpr hα)) hn)
      (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ B*‖x-y‖^α := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem finite_upper {J : Type*} [Fintype J] [Nonempty J] (A : J → ℝ) :
    ∃ B : ℝ, ∀ j, A j≤B := by
  obtain ⟨i,_,H⟩ := Finset.exists_max_image Finset.univ A Finset.univ_nonempty
  exact ⟨A i,fun j => H j (Finset.mem_univ j)⟩

end Ricci5.Kummer.Concentration
