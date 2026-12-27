import Ricci5.KummerTubeSeedJets
import Ricci5.KummerMovingDisk
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The prescribed cutoff of the two-mode heat seed is a smooth function
of the actual circle point and signed time on the preterminal strip. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function
open scoped Manifold ContDiff
namespace Ricci5.CircleHeat
open Polynomial.Chebyshev Ricci5.Kummer

private abbrev timeCircleModel := (𝓘(ℝ,ℝ)).prod (𝓡 1)

private theorem scalarProduct {f g : ℝ × Circle → ℝ}
    (hf : ContMDiff timeCircleModel 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff timeCircleModel 𝓘(ℝ,ℝ) ∞ g) :
    ContMDiff timeCircleModel 𝓘(ℝ,ℝ) ∞ (fun p => f p*g p) :=
  contDiff_mul.contMDiff.comp (hf.prodMk_space hg)

private theorem polySmooth (P : Polynomial ℝ) : ContDiff ℝ ∞ (fun x : ℝ => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a => simpa only [Polynomial.eval_monomial, id_eq] using
      (contDiff_const (c:=a)).mul ((contDiff_id (𝕜:=ℝ) (E:=ℝ)).pow n)

def circleMode (n : ℕ) (k : ℤ) (p : ℝ × Circle) : ℝ :=
  shiftPower 0 n (fun l => Real.exp (-((l:ℝ)^2)*p.1)*(T ℝ l).eval (p.2:ℂ).re) k

theorem circleMode_smooth (n : ℕ) (k : ℤ) : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞ (circleMode n k) := by
  induction n generalizing k with
  | zero =>
    letI : Fact (Module.finrank ℝ ℂ=1+1) := finrank_real_complex_fact'
    let incl : Circle → ℂ := fun z => z.val
    have cl : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ incl := contMDiff_coe_sphere (E:=ℂ) (n:=1)
    have snd : ContMDiff timeCircleModel (𝓡 1) ∞ (Prod.snd : ℝ × Circle → Circle) := contMDiff_snd
    have coef : ContMDiff timeCircleModel 𝓘(ℝ,ℝ) ∞ (fun p : ℝ × Circle => (T ℝ k).eval (p.2:ℂ).re) :=
      (polySmooth (T ℝ k)).contMDiff.comp (Complex.reCLM.contDiff.contMDiff.comp (cl.comp snd))
    have decay : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-((k:ℝ)^2)*t)) := by fun_prop
    exact scalarProduct (decay.contMDiff.comp contMDiff_fst) coef
  | succ n ih =>
    change ContMDiff _ _ _ (fun p : ℝ × Circle =>
      (circleMode n (k+1) p+circleMode n (k-1) p)/2-0*circleMode n k p)
    simpa only [div_eq_mul_inv,zero_mul,sub_zero,Pi.add_apply] using
      scalarProduct ((ih (k+1)).add (ih (k-1))) (contMDiff_const (c:=(2:ℝ)⁻¹))

theorem circleMode_exp (n : ℕ) (k : ℤ) (s z : ℝ) : circleMode n k (s,Circle.exp z)=jet 0 n k 0 s z := by
  induction n generalizing k with
  | zero =>
    change Real.exp _*(T ℝ k).eval ((Circle.exp z:Circle):ℂ).re=
      Real.exp _*(k:ℝ)^0*Real.cos ((k:ℝ)*z+(0:ℕ)*(Real.pi/2))
    simp [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,T_real_cos]
  | succ n ih =>
    change (circleMode n (k+1) _+circleMode n (k-1) _)/2-0*circleMode n k _=
      (jet 0 n (k+1) 0 s z+jet 0 n (k-1) 0 s z)/2-0*jet 0 n k 0 s z
    rw [ih,ih,ih]

def circleSquare (m : ℕ) (p : ℝ × Circle) := circleMode (2*m) 0 p^2+circleMode (2*m+1) 0 p^2

theorem circleSquare_smooth (m : ℕ) : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞ (circleSquare m) :=
  by
    have a := scalarProduct (circleMode_smooth (2*m) 0) (circleMode_smooth (2*m) 0)
    have b := scalarProduct (circleMode_smooth (2*m+1) 0) (circleMode_smooth (2*m+1) 0)
    change ContMDiff _ _ _ (fun p : ℝ × Circle => circleMode (2*m) 0 p^2+circleMode (2*m+1) 0 p^2)
    simp only [pow_two]; exact a.add b

def circleCut (m : ℕ) (lam : ℝ) (p : ℝ × Circle) := lam^(2*tubePower)*(circleSquare m p)^(tubePower/2)

theorem circleCut_exact (m : ℕ) {lam : ℝ} (hl : 0≤lam) (s z : ℝ) :
    circleCut m lam (s,Circle.exp z)=tubeRadius m lam s z^2 := by
  let D := (jet 0 (2*m) 0 0 s z)^2+(jet 0 (2*m+1) 0 0 s z)^2
  have hn : 0≤D := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have e : circleSquare m (s,Circle.exp z)=D := by simp [circleSquare,circleMode_exp,D]
  unfold circleCut tubeRadius seedRadius seedNorm
  rw [e]
  change lam^(2*tubePower)*D^(tubePower/2)=((lam*Real.sqrt (Real.sqrt D))^tubePower)^2
  rw [←Real.rpow_natCast,←Real.rpow_mul (mul_nonneg hl (Real.sqrt_nonneg _)),
    Real.mul_rpow hl (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    ←Real.rpow_mul hn,←Real.rpow_mul hn]
  push_cast; congr 2 <;> ring

theorem circleCut_smoothAt (m : ℕ) (lam : ℝ) {p : ℝ × Circle} (h : 0<circleSquare m p) :
    ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞ (circleCut m lam) p :=
  contDiff_mul.contMDiff.contMDiffAt.comp p (contMDiffAt_const.prodMk_space
    ((Real.contDiffAt_rpow_const_of_ne h.ne').contMDiffAt.comp p ((circleSquare_smooth m) p)))

theorem circleSquare_preterminal (m : ℕ) : ∃ h : ℝ, 0<h ∧ ∀ s∈Ioo (-h) 0, ∀ z, 0<circleSquare m (s,z) := by
  obtain ⟨h,hh,ne⟩ := seed_radius_preterminal m (lam:=1) zero_lt_one
  refine ⟨h,hh,fun s hs z => ?_⟩
  have e := ne s hs (Complex.arg (z:ℂ))
  simp only [seedRadius,one_mul,Real.sqrt_pos,seedNorm] at e
  rw [←Circle.exp_arg z]
  simpa only [circleSquare,circleMode_exp] using e

theorem actual_cut_preterminal (m : ℕ) : ∃ h : ℝ, 0<h ∧ ∀ᶠ lam : ℝ in 𝓝[>] 0,
    ∀ t∈Ioo (-h) 0, ∀ z : Circle, 0<circleCut m lam (t,z) ∧ circleCut m lam (t,z)<coreRadius^2 ∧
      ContMDiffAt ((𝓘(ℝ,ℝ)).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞ (circleCut m lam) (t,z) := by
  obtain ⟨h,hh,pos⟩ := circleSquare_preterminal m
  let domain := (Icc (-h) 0) ×ˢ (univ : Set Circle)
  have compact : IsCompact domain := isCompact_Icc.prod isCompact_univ
  obtain ⟨B,hB⟩ := compact.bddAbove_image (circleSquare_smooth m).continuous.continuousOn
  let K := (max 1 B)^(tubePower/2)
  have ep : 0<2*tubePower := by norm_num [tubePower]
  have cont : ContinuousAt (fun l : ℝ => l^(2*tubePower)*K) 0 :=
    (Real.continuousAt_rpow_const _ _ (Or.inr ep.le)).mul continuousAt_const
  have small : ∀ᶠ l : ℝ in 𝓝 0, l^(2*tubePower)*K<coreRadius^2 :=
    cont.eventually_lt continuousAt_const (by simpa [Real.zero_rpow ep.ne'] using sq_pos_of_pos coreRadius_pos)
  refine ⟨h,hh,?_⟩
  filter_upwards [small.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ l : ℝ in 𝓝[>] 0, 0<l)] with l hl pl
  intro t ht z
  have fp := pos t ht z
  have hb : circleSquare m (t,z)≤B := hB ⟨(t,z),⟨⟨ht.1.le,ht.2.le⟩,mem_univ _⟩,rfl⟩
  have le : circleSquare m (t,z)^(tubePower/2)≤K := Real.rpow_le_rpow fp.le (hb.trans (le_max_right _ _))
    (by norm_num [tubePower])
  refine ⟨mul_pos (Real.rpow_pos_of_pos pl _) (Real.rpow_pos_of_pos fp _),?_,circleCut_smoothAt _ _ fp⟩
  exact (mul_le_mul_of_nonneg_left le (Real.rpow_nonneg pl.le _)).trans_lt hl

end Ricci5.CircleHeat
