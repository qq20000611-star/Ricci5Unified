import Ricci5.KummerB3Quadratic

/-! # Differentiating the actual moving velocity in a fixed L² marking -/
noncomputable section
open Set Filter Topology Matrix
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.Projection.Graph
open Ricci5.PeriodMoments.Harmonic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : Submodule ℝ H}
  {e : I → H} {k : J → H}

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem row_derivative {u : ℝ → Matrix I J ℝ} {v : Matrix I J ℝ} {t : ℝ}
    (d : ∀ i j, HasDerivAt (fun s => u s i j) (v i j) t) (i : I) :
    HasDerivAt (fun s => row e k (u s) i) (speed k v i) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (d i j).smul_const (k j))
  exact h.const_sub (e i)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem speed_perp {v : Matrix I J ℝ} (hk : ∀ j, k j ∈ Pᗮ) (i : I) :
    speed k v i ∈ Pᗮ := by
  apply Submodule.neg_mem
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hk j)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem row_perp {u : Matrix I J ℝ} (he : ∀ i, e i ∈ Pᗮ) (hk : ∀ j, k j ∈ Pᗮ)
    (i : I) : row e k u i ∈ Pᗮ :=
  (Pᗮ).sub_mem (he i) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hk j))

variable [CompleteSpace H] [P.HasOrthogonalProjection]
  {G C : ℝ → End H} {L R Q : End H} {t : ℝ}
  {u : ℝ → Matrix I J ℝ} {A : I → ℝ → H} {B : J → ℝ → H}
  {v : Matrix I J ℝ}

omit [CompleteSpace H] in
theorem standard_eq {x : H} (h : x ∈ Pᗮ) : standard P x = x := by
  rw [standard,P.starProjection_apply_eq_zero_iff.mpr h,sub_zero]

omit [Fintype I] [DecidableEq J] in
theorem Half.center {a : Matrix I J ℝ} {F : I → H}
    (h : Half P e k 1 a F) (he : ∀ i, e i ∈ Pᗮ) (hk : ∀ j, k j ∈ Pᗮ) :
    F = row e k a := by
  funext i
  have z : F i ∈ Pᗮ := (h.harmonic i).2
  exact (standard_eq z).symm.trans (((class_iff P).mp (h.harmonic i).1).trans
    (standard_eq (row_perp he hk i)))

omit [CompleteSpace H] [P.HasOrthogonalProjection] in
theorem Germ.velocity (h : Germ P e k G u A B t) (one : G t = 1)
    (d : HasDerivAt G (-L) t)
    (hv : probe L (fun i => A i t) (fun j => B j t) = v) (i : I) (j : J) :
    HasDerivAt (fun s => u s i j) (v i j) t := by
  apply (h.at_center one d i j).congr_deriv
  rw [← hv]
  change 1/2*⟪-L (A i t),B j t⟫ = (-1/2)*⟪L (A i t),B j t⟫
  rw [inner_neg_left]
  ring

/-- C(s) acts by the current deformation S(s). Its derivative is the
action of D_z S minus that of S γ⁻¹ S, from differentiating the inverse.
The conclusion is the corrected second derivative in (5). -/
theorem Germ.acceleration (h : Germ P e k G u A B t) (one : G t = 1)
    (d : ∀ᶠ s in 𝓝 t, HasDerivAt G (-(G s*C s)) s)
    (he : ∀ i, e i ∈ Pᗮ) (hk : ∀ j, k j ∈ Pᗮ)
    (c : C t = L) (dc : HasDerivAt C (R-Q) t)
    (adj : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫)
    (inv : IsUnit (gram (u t)).det)
    (pp : probe L (fun i => A i t) (fun i => A i t) = 0)
    (mm : probe L (fun j => B j t) (fun j => B j t) = 0)
    (harm : ∀ i, L (A i t) ∈ Pᗮ)
    (opp : ∀ i j, ⟪L (A i t),L (B j t)⟫ = 0)
    (hv : probe L (fun i => A i t) (fun j => B j t) = v) (i : I) (j : J) :
    HasDerivAt (deriv (fun s => u s i j))
      (correction (u t) v i j + probe (R-Q) (fun l => A l t) (fun l => B l t) i j) t := by
  have hm := h.tested_rate one d i j
  have dg := d.self_of_nhds
  rw [one,c,one_mul] at dg
  have hu := h.velocity one dg hv
  have a := row_derivative (e := e) (k := k) hu i
  have b := row_derivative (e := k) (k := e) (u := fun s => (u s)ᵀ) (v := vᵀ)
    (fun l n => hu n l) j
  unfold Germ at h
  have z := h.self_of_nhds
  rw [one] at z
  have ha := z.plus.center he hk (P := P)
  have hb := z.minus.center hk he (P := P)
  have dc' : HasDerivAt C (-(Q-R)) t := by rwa [neg_sub]
  have pr := hessian P one dg c dc' a b
    (A := A i) (B := B j) (h.mono fun _ k => k.plus.harmonic i)
    (h.mono fun _ k => k.minus.harmonic j) adj (harm i) (opp i j)
  apply (pr.congr_of_eventuallyEq hm).congr_deriv
  rw [standard_eq (speed_perp hk _),standard_eq (speed_perp he _),
    hessian_graph inv adj ha hb pp mm hv]
  simp only [probe,of_apply,_root_.sub_apply,inner_sub_left]
  ring

end Ricci5.Kummer.Projection.Graph
