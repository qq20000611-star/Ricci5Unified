import Ricci5.KummerB3Period

/-! # Differential and quadratic error of the actual period map -/
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.Projection.Graph
open Ricci5.PeriodMoments.Harmonic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Submodule ℝ H}
  {e : I → H} {k : J → H}
  {L G : End H} {u : Matrix I J ℝ} {A : I → H} {B : J → H}

open Asymptotics

theorem Frame.remainder {F : End H} {v : Matrix I J ℝ} {C : I → H} {D : J → H}
    (r : Frame P e k G u A B) (s : Frame P e k F v C D) (h : Elliptic F) (i : I) (j : J) :
    |v i j - u i j - probeAt (A i) (B j) (F-G)| ≤ ‖A i‖ * ‖B j‖ * ‖F-G‖^2 := by
  rw [r.polarize s,probeAt_apply,← mul_sub,← inner_sub_right,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  calc
    _ ≤ 1/2*((‖F-G‖*‖A i‖)*(2*‖F-G‖*‖B j‖)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
        ((F-G).le_opNorm _) (s.minus.lipschitz r.minus h j) (norm_nonneg _) (by positivity))
    _ = _ := by ring

variable [CompleteSpace H] [P.HasOrthogonalProjection]

theorem Signature.differential (s : Signature P L e k)
    (a : Frame P e k 1 u A B) (i : I) (j : J) :
    HasFDerivWithinAt (fun G => (periods P L e k G).coord i j)
      (probeAt (A i) (B j)) {G | Density L G} 1 := by
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  apply IsLittleO.of_bound
  intro ε he
  let K := ‖A i‖ * ‖B j‖
  have c : ∀ᶠ G : End H in 𝓝 1, K * ‖G-1‖ < ε := by
    have t : Continuous (fun G : End H => K * ‖G-1‖) := by fun_prop
    exact t.continuousAt (gt_mem_nhds (by simpa using he : K * ‖(1:End H)-1‖ < ε))
  have ell := near_id (x:=(1 : End H)) continuousAt_id rfl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds c,
    mem_nhdsWithin_of_mem_nhds ell] with F d b h
  rw [s.unique (Density.one L) elliptic_one a,Real.norm_eq_abs]
  refine (a.remainder (s.frame d h) h i j).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right b.le (norm_nonneg _)

theorem Signature.derivative (s : Signature P L e k)
    (a : Frame P e k 1 u A B) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → End H} {x : E} {f : E →L[ℝ] End H}
    (r : ∀ᶠ y in 𝓝 x, Density L (g y)) (e₀ : g x = 1) (d : HasFDerivAt g f x)
    (i : I) (j : J) :
    HasFDerivAt (fun y => (periods P L e k (g y)).coord i j)
      ((probeAt (A i) (B j)).comp f) x := by
  have h := near_id d.continuousAt e₀
  let W := fun y => periods P L e k (g y)
  have q : ∀ᶠ y in 𝓝 x, Frame P e k (g y) (W y).coord (W y).self (W y).anti :=
    (r.and h).mono fun _ t => s.frame t.1 t.2
  have b := graph_fderiv (u:=fun y => (W y).coord) (A:=fun y => (W y).self)
    (B:=fun y => (W y).anti) q h d i j
  have c : W x = ⟨u,A,B⟩ := by
    unfold W
    rw [e₀,s.unique (Density.one L) elliptic_one a]
  rw [c] at b
  exact b

end Ricci5.Kummer.Projection.Graph

