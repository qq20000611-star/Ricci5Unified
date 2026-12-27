import Ricci5.KummerB4Homogeneous

/-! # Lipschitz control of a quadratic expression including its coefficient dependence -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [FiniteDimensional ℝ E]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}
variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem H.normalized_sub (a : H d w f) (b : H d w g)
    (z : H d u (fun x => f x-g x)) :
    Nearby d (w⁻¹*u) (unitPart w f) (unitPart w g) := by
  have v := z.scale (u:=w⁻¹) (fun i => inv_nonneg.mpr (a.nonneg i))
  exact ⟨a.normalize,b.normalize,v.congr fun x => by simp [unitPart,scaleBy,smul_sub]⟩

theorem Homogeneous.quadratic {m : Points I → F} {P : E → F → G}
    (p : Homogeneous 2 P) (e : Nearby d u f g) (a : H d w l) (b : H d w m)
    (c : H d u (fun x => l x - m x)) {C : ℝ} (z : ∀ i, w i ≤ C) :
    H d (w*u) (fun x => P (f x) (l x) - P (g x) (m x)) := by
  have j := a.normalized_sub b c
  have p₁ : Nearby d (u+w⁻¹*u) f g :=
    e.mono fun i => le_add_of_nonneg_right (j.dist.nonneg i)
  have p₂ : Nearby d (u+w⁻¹*u) _ _ :=
    j.mono fun i => le_add_of_nonneg_left (e.dist.nonneg i)
  have h := ((p₁.pair p₂).map p.smooth).dist.scale (u:=w^2)
    (fun i => sq_nonneg (w i))
  have hc : 1 ≤ max 0 C + 1 := le_add_of_nonneg_left (le_max_left _ _)
  refine (h.weaken _ hc ?_).congr (fun x => ?_)
  swap
  · simp only [scaleBy,Pi.pow_apply,smul_sub,←p.scale,a.recover,b.recover]
  intro i
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.inv_apply,Pi.add_apply]
  by_cases y : w i = 0
  · simp [y]
  have m₀ := mul_nonneg (a.nonneg i) (e.dist.nonneg i)
  calc
    _ = (w i+1)*(w i * u i) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_left ((z i).trans (le_max_right _ _)) _) m₀

end Ricci5.Kummer.Residual
