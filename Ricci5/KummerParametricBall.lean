import Ricci5.KummerSchauderKernel
import Mathlib.Analysis.Calculus.MeanValue

/-! A compact set of parameters with moving closed chart balls. No
regularity of the center beyond continuity is needed for the estimates
in the two variables that move within a fixed parameter slice. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open Schauder

def chartCylinder {X : Type*} (K : Set X) (o : X → E) (t ρ δ : ℝ) :
    Set ((ℝ × X) × E) :=
  {z | z.1.1 ∈ closedBall t ρ ∧ z.1.2 ∈ K ∧ z.2 ∈ closedBall (o z.1.2) δ}

theorem isCompact_chartCylinder {X : Type*} [TopologicalSpace X]
    {K : Set X} {o : X → E} (hK : IsCompact K) (ho : Continuous o) (t ρ δ : ℝ) :
    IsCompact (chartCylinder K o t ρ δ) := by
  let T : (ℝ × X) × E → (ℝ × X) × E := fun z => (z.1, z.2 + o z.1.2)
  have ct : Continuous T :=
    continuous_fst.prodMk (continuous_snd.add (ho.comp (continuous_snd.comp continuous_fst)))
  have eq : chartCylinder K o t ρ δ =
      T '' ((closedBall t ρ ×ˢ K) ×ˢ closedBall (0:E) δ) := by
    ext z
    constructor
    · rintro ⟨hb,hq,hx⟩
      refine ⟨(z.1,z.2 - o z.1.2),⟨⟨hb,hq⟩,?_⟩,?_⟩
      · exact mem_closedBall_zero_iff.mpr (by rwa [← dist_eq_norm, ← mem_closedBall])
      · simp [T]
    · rintro ⟨w,⟨⟨hb,hq⟩,hx⟩,rfl⟩
      refine ⟨hb,hq,?_⟩
      change w.2 + o w.1.2 ∈ closedBall (o w.1.2) δ
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact mem_closedBall_zero_iff.mp hx
  rw [eq]
  exact (((isCompact_closedBall t ρ).prod hK).prod (isCompact_closedBall (0:E) δ)).image ct

theorem cylinder_bound {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set X} {o : X → E}
    {t ρ δ : ℝ} {F : (ℝ × X) × E → V}
    (hK : IsCompact K) (ho : Continuous o)
    (hf : ∀ z ∈ chartCylinder K o t ρ δ, ContDiffAt ℝ 1 F z) :
    ∃ M : ℝ, 0 < M ∧ (∀ z ∈ chartCylinder K o t ρ δ, ‖F z‖ ≤ M) ∧
      (∀ q ∈ K, ∀ b ∈ closedBall t ρ, ∀ c ∈ closedBall t ρ,
        ∀ x ∈ closedBall (o q) δ, ‖F ((b,q),x) - F ((c,q),x)‖ ≤ M * dist b c) ∧
      (∀ q ∈ K, ∀ b ∈ closedBall t ρ, ∀ x ∈ closedBall (o q) δ,
        ∀ y ∈ closedBall (o q) δ, ‖F ((b,q),x) - F ((b,q),y)‖ ≤ M * dist x y) := by
  have hc := isCompact_chartCylinder hK ho t ρ δ
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f:=F)
    (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (f:=fderiv ℝ F)
    (fun z hz => ((hf z hz).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt)
  let M := max 1 (max A D)
  have hAM : A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hDM : D ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have slice (q : X) (hq : q ∈ K) (b : ℝ) (hb : b ∈ closedBall t ρ)
      (c : ℝ) (hc' : c ∈ closedBall t ρ) (x : E) (hx : x ∈ closedBall (o q) δ)
      (y : E) (hy : y ∈ closedBall (o q) δ) :
      ‖F ((b,q),x) - F ((c,q),y)‖ ≤ M * max (dist b c) (dist x y) := by
    let S := (closedBall t ρ ×ˢ ({q} : Set X)) ×ˢ closedBall (o q) δ
    have sub : S ⊆ chartCylinder K o t ρ δ := by
      rintro ⟨⟨a,p⟩,z⟩ ⟨⟨ha,hp⟩,hz⟩
      change p = q at hp
      subst p
      exact ⟨ha,hq,hz⟩
    have cv : Convex ℝ S :=
      ((convex_closedBall _ _).prod (convex_singleton q)).prod (convex_closedBall _ _)
    have m := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf z (sub hz)).differentiableAt (by simp))
      (fun z hz => (hD z (sub hz)).trans hDM)
      (show ((c,q),y) ∈ S from ⟨⟨hc',rfl⟩,hy⟩)
      (show ((b,q),x) ∈ S from ⟨⟨hb,rfl⟩,hx⟩)
    rw [← dist_eq_norm ((b,q),x) ((c,q),y), Prod.dist_eq, Prod.dist_eq, dist_self,
      max_eq_left dist_nonneg] at m
    exact m
  refine ⟨M,zero_lt_one.trans_le (le_max_left _ _),fun z hz => (hA z hz).trans hAM,?_,?_⟩
  · intro q hq b hb c hc' x hx
    simpa only [dist_self, max_eq_left dist_nonneg] using slice q hq b hb c hc' x hx x hx
  · intro q hq b hb x hx y hy
    simpa only [dist_self, max_eq_right dist_nonneg] using slice q hq b hb b hb x hx y hy

end Ricci5.Kummer.RealGeometry

