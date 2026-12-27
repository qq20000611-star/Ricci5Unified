import Ricci5.KummerUpgradeTouch

/-! # Quadratic comparison for nonconstant principal coefficients -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Upgrade

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

theorem sm_sub (f : Smooth T F z) (g : Smooth T G z) :
    Smooth T (F-G) z := ⟨f.space.sub g.space,f.time.sub g.time⟩

theorem principal_sub (q : Coeff J) (p : 0 < T) (h : z ∈ slab T)
    (f : Smooth T F z) (g : Smooth T G z) :
    q.principal T (F-G) z = q.principal T F z - q.principal T G z := by
  apply eq_sub_iff_add_eq.mpr
  rw [←q.principal_add (sm_sub f g) g p h,sub_add_cancel]

theorem penalty_smooth (K ε : ℝ) : Smooth T (penalty K ε) z := by
  apply Smooth.of_c2
  unfold penalty
  simp only [EuclideanSpace.real_norm_sq_eq]
  fun_prop

lemma dp (K ε : ℝ) (j : Ix) (z : Y) : ds j (penalty K ε) z = ε * (2 * ⟪z.2,e j⟫) := by
  have h := (penalty_smooth (T:=1) (z:=z) K ε).space.differentiableAt (by simp)
  have a := line_dx (x:=z.2) (s:=0) (i:=j) (f:=slice (penalty K ε) z.1) (by simpa)
  simpa [ds,dx] using a.unique (line_cost K ε _ 0 _ j)

lemma d2p (K ε : ℝ) (i j : Ix) (z : Y) :
    ds i (ds j (penalty K ε)) z = if i=j then 2*ε else 0 := by
  let f := slice (ds j (penalty K ε)) z.1
  have h : DifferentiableAt ℝ f z.2 := dx_diff (penalty_smooth (T:=1) (z:=z) K ε).space j
  have a := line_dx (x:=z.2) (s:=0) (i:=i) (f:=f) (by simpa)
  have g (r : ℝ) : f (z.2+r • e i) = ε*(2*(⟪z.2,e j⟫ + r * ⟪e i,e j⟫)) := by
    simp [f,slice,dp,inner_add_left,real_inner_smul_left]
  have b := (((((hasDerivAt_id' (0:ℝ)).mul_const ⟪e i,e j⟫).const_add
    ⟪z.2,e j⟫).const_mul 2).const_mul ε)
  simp only [g] at a
  have r := a.unique b
  rw [zero_smul,add_zero] at r
  change dx i f z.2 = _
  rw [r]
  by_cases e' : i=j
  · subst j
    simp [mul_comm]
  simp [e,e',EuclideanSpace.inner_single_left]

theorem penalty_lower (q : Coeff J) (h : z ∈ slab T) (p : 0 < T)
    (b : ∀ i, q.A i i z ≤ 21/20) (K : ℝ) (r : 0 < ε) :
    K < q.principal T (penalty K ε) z := by
  have v : rate T (penalty K ε) z = K+11*ε := by
    unfold rate penalty
    simpa only [mul_one] using ((((hasDerivAt_id' z.1).const_mul (K+11*ε)).add_const
      (ε*‖z.2‖^2)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc p _ h))
  simp only [Coeff.principal,v,d2p,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have d := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (b i) (show 0 ≤ 2*ε by positivity))
  simp only [Finset.sum_const,Finset.card_univ,Ix,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at d
  linarith

end Ricci5.Upgrade
