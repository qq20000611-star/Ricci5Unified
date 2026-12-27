import Ricci5.KummerPeriodHessian
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Continuity of both halves of a Hodge graph

Use fixed closed representatives e, k of a Q-orthonormal basis of signature
(+I,−J), with P the closed subspace of exact forms. Our coordinates are
u_ij = Q(k_j,p_i), so that p_i = e_i − Σ u_ij k_j. The negative graph has
the transposed coefficient array. No derivative of the graph, and no
derivative of any harmonic representative, is required for the lemma below.
-/
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.Projection.Graph
open Ricci5.PeriodMoments.Harmonic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Submodule ℝ H}
  {e : I → H} {k : J → H}

def row (e : I → H) (k : J → H) (u : Matrix I J ℝ) (i : I) := e i - ∑ j, u i j • k j

/-- Hodge representatives with the two blocks of their star pairings.
Both signs give the same equations after swapping e and k. -/
structure Half (P : Submodule ℝ H) (e : I → H) (k : J → H) (G : End H)
    (u : Matrix I J ℝ) (A : I → H) : Prop where
  harmonic : ∀ i, represents P G (row e k u i) (A i)
  own : ∀ i l, ⟪G (A i),e l⟫ = if i=l then 1 else 0
  other : ∀ i j, ⟪G (A i),k j⟫ = u i j

variable {G F : End H} {u v : Matrix I J ℝ} {A C : I → H}

theorem against_class {x y z : H} (h : x ∈ Pᗮ) (r : y-z ∈ P) : ⟪x,y⟫ = ⟪x,z⟫ := by
  have e := (P.mem_orthogonal' x).mp h _ r
  rwa [inner_sub_right,sub_eq_zero] at e

omit [Fintype I] [DecidableEq J] in
theorem Half.pair (h : Half P e k G u A) (g : Half P e k F v C) (i l : I) :
    ⟪G (A i),C l⟫ = (if i=l then 1 else 0) - ∑ j, v l j * u i j := by
  rw [against_class (h.harmonic i).2 (g.harmonic l).1,row,inner_sub_right,
    h.own,inner_sum]
  simp only [real_inner_smul_right,h.other]

omit [Fintype I] [DecidableEq J] in
theorem Half.monotonicity (h : Half P e k G u A) (g : Half P e k F v C) (i : I) :
    ⟪G (A i) - F (C i), A i - C i⟫ ≤ 0 := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,h.pair h,h.pair g,g.pair h,g.pair g]
  have H : (∑ j, (u i j - v i j)^2) ≥ 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [sq,sub_mul,mul_sub,Finset.sum_sub_distrib] at H
  linarith

def Elliptic (G : End H) : Prop := ∀ z, ‖z‖^2/2 ≤ ⟪G z,z⟫

theorem elliptic_near {G : End H} (h : ‖G-1‖ < 1/2) : Elliptic G := by
  intro z
  have e := (abs_real_inner_le_norm ((G-1) z) z).trans
    (mul_le_mul_of_nonneg_right ((G-1).le_of_opNorm_le h.le _) (norm_nonneg z))
  rw [_root_.sub_apply,one_apply_eq_self,inner_sub_left,
    real_inner_self_eq_norm_sq] at e
  linarith [(abs_le.mp e).1]

omit [Fintype I] [DecidableEq J] in
theorem Half.lipschitz (h : Half P e k G u A) (g : Half P e k F v C)
    (hG : Elliptic G) (i : I) :
    ‖A i - C i‖ ≤ 2*‖G-F‖*‖C i‖ := by
  let z := A i-C i
  have e : ⟪G z,z⟫ ≤ ⟪(F-G) (C i),z⟫ := by
    unfold z
    rw [map_sub,_root_.sub_apply,inner_sub_left,inner_sub_left]
    have a := h.monotonicity g i
    rw [inner_sub_left] at a
    linarith
  have k' := ((hG z).trans e).trans ((le_abs_self _).trans
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((F-G).le_opNorm (C i)) (norm_nonneg z))))
  rw [norm_sub_rev F G] at k'
  change ‖z‖ ≤ _
  rcases (norm_nonneg z).eq_or_lt with ht|ht
  · rw [← ht]; positivity
  exact (mul_le_mul_iff_left₀ ht).mp (by linarith)

omit [Fintype I] [DecidableEq J] in
theorem half_continuous {G : ℝ → End H} {u : ℝ → Matrix I J ℝ} {A : I → ℝ → H}
    {t : ℝ} (hc : ContinuousAt G t)
    (h : ∀ᶠ s in 𝓝 t, Half P e k (G s) (u s) (fun i => A i s))
    (a : ∀ᶠ s in 𝓝 t, Elliptic (G s)) (i : I) : ContinuousAt (A i) t := by
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (show ∀ᶠ s in 𝓝 t, ‖A i s-A i t‖ ≤ 2*‖G s-G t‖*‖A i t‖ by
      filter_upwards [h,a] with s hs ha
      exact hs.lipschitz h.self_of_nhds ha _)
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hc).const_mul 2).mul_const ‖A i t‖

end Ricci5.Kummer.Projection.Graph
