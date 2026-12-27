import Ricci5.KummerOrbitCoupledMollify

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 160000
local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {S : Set C2} {P : C2 → CoupledRows} {w : C2 → ChartTriple} {κ : C2 → ℝ}

def TripleSource (n : ℕ) (S : Set C2) (P : C2 → CoupledRows) (w : C2 → ChartTriple) : Prop :=
  ∀ j : Fin 3 × Fin 3, ∃ f : C2 → ℝ, ChartOrder n f ∧ HasCompactSupport f ∧
    EqOn f (fun y => P y (w y) j.1 j.2) S

theorem TripleSource.envelope (hw : MemLp w 2 windowHaar) (h : TripleSource 1 S P w) :
    ∃ (f : Fin 3 × Fin 3 → C2 → ℝ) (G : C2 → ℝ), MemLp G 2 windowHaar ∧
      (∀ x, ‖w x‖ ≤ G x) ∧
      (∀ j, MemLp (f j) 2 windowHaar ∧ EqOn (f j) (fun y => P y (w y) j.1 j.2) S) ∧
      ∀ κ, ContDiff ℝ ∞ κ → HasCompactSupport κ → ∀ x v : C2, ‖v‖ ≤ 1 → ∀ j,
        |chartMollify (f j) (jetKernelDir κ v) x| ≤
          sourceConstant * chartMollify G (jetKernelCost κ) x := by
  choose f e using h
  have hf (j) := (e j).1.mem
  have jet (j) (i) : ∃ g, ChartWeakDerivative (f j) (tangentBasis i) g := by
    have a := (e j).1
    rw [ChartOrder] at a
    obtain ⟨g,dg,_⟩ := a.2 i
    exact ⟨g,dg⟩
  choose g dg using jet
  let T (j) (x) := ∑ i, |g j i x|
  let G (x) := ‖w x‖ + ∑ j, T j x
  have tn (j x) : 0 ≤ T j x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have mw : MemLp G 2 windowHaar := by
    apply MemLp.add hw.norm
    apply memLp_finsetSum
    intro j _
    apply memLp_finsetSum
    intro i _
    simpa only [Real.norm_eq_abs] using (dg j i).1.norm
  have gb (j i x) : |g j i x| ≤ G x := by
    have a : |g j i x| ≤ T j x :=
      Finset.single_le_sum (f:=fun k => |g j k x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact a.trans ((Finset.single_le_sum (f:=fun k => T k x) (fun k _ => tn k x)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (norm_nonneg _)))
  refine ⟨f,G,mw,fun x => le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => tn j x),
    fun j => ⟨hf j,(e j).2.2⟩,?_⟩
  intro k hs hc x v hv j
  obtain ⟨ct,cp,_⟩ := jetKernelCost_properties hs hc
  let L := fderiv ℝ (chartMollify (f j) k) x
  have l (u) : L u = chartMollify (f j) (jetKernelDir k u) x :=
    chartMollify_derivative ((hf j).locallyIntegrable (by norm_num)) hs hc x u
  have a (i) : |L (tangentBasis i)| ≤ chartMollify G (jetKernelCost k) x := by
    rw [l,(dg j i).reflected hs hc]
    exact chartMollify_compare (dg j i).1 mw (gb j i) hs.continuous hc ct cp
      (fun y => le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))) _
  rw [←l,←tangentBasis.sum_repr v,map_sum,sourceConstant,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,smul_eq_mul,abs_mul]
  have z : |tangentBasis.repr v i| ≤ ‖jetBasis i‖ := by
    rw [←Real.norm_eq_abs]
    exact ((jetBasis i).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  exact mul_le_mul z (a i) (abs_nonneg _) (norm_nonneg _)

variable {w : C2 → ChartTriple} {κ G : C2 → ℝ} {S : Set C2} {P : C2 → CoupledRows} {D : ℝ}
  {f : Fin 3 × Fin 3 → C2 → ℝ}

theorem triple_forced_symbol (hw : Integrable w windowHaar) (hs : ContDiff ℝ ∞ κ)
    (hc : HasCompactSupport κ) (dp : 0 ≤ D)
    (lip : ∀ x ∈ S, ∀ y ∈ S, ‖P x - P y‖ ≤ D*‖x-y‖)
    (mg : MemLp G 2 windowHaar) (major : ∀ y, ‖w y‖ ≤ G y)
    (fe : ∀ j, MemLp (f j) 2 windowHaar ∧ EqOn (f j) (fun y => P y (w y) j.1 j.2) S)
    {x v : C2} (hx : x ∈ S) (hv : ‖v‖ ≤ 1) (sub : tsupport (fun y => κ (x-y)) ⊆ S)
    (j : Fin 3 × Fin 3) :
    ‖P x (fderiv ℝ (smoothTriple w κ) x v) j.1 j.2 - chartMollify (f j) (jetKernelDir κ v) x‖ ≤
      D * chartMollify G (jetKernelCost κ) x := by
  obtain ⟨ct,cp,nn⟩ := jetKernelCost_properties hs hc
  have it := chartMollify_int (mg.locallyIntegrable (by norm_num)) ct cp x
  have cd : Continuous (jetKernelDir κ v) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have i := smoothTriple_int hw.locallyIntegrable cd (hc.fderiv_apply ℝ v) x
  have k := chartMollify_int ((fe j).1.locallyIntegrable (by norm_num)) cd (hc.fderiv_apply ℝ v) x
  let L := (ContinuousLinearMap.proj j.2 : Period →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj j.1 : (Fin 3 → Period) →L[ℝ] Period).comp (P x))
  rw [smoothTriple_derivative hw hs hc]
  change ‖L (∫ y, jetKernelDir κ v (x-y) • w y ∂windowHaar) - _‖ ≤ _
  rw [←L.integral_comp_comm i,chartMollify_eval,chartMollify_eval,←integral_sub
    (L.integrable_comp i) k,←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono ((L.integrable_comp i).sub k).norm (it.const_mul D)
  intro y
  have gy := (norm_nonneg _).trans (major y)
  dsimp only [Pi.sub_apply]
  rw [map_smul,smul_eq_mul,mul_comm (f j y),←mul_sub,norm_mul]
  by_cases hy : y ∈ S
  · have dd : ‖jetKernelDir κ v (x-y)‖ ≤ ‖fderiv ℝ κ (x-y)‖ :=
      ((fderiv ℝ κ (x-y)).le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
    have pw : ‖L (w y) - f j y‖ ≤ D*‖x-y‖*G y := by
      rw [(fe j).2 hy]
      apply (norm_le_pi_norm (((P x - P y) (w y)) j.1) j.2).trans
      exact (norm_le_pi_norm ((P x - P y) (w y)) j.1).trans
        (((P x - P y).le_opNorm _).trans
          (mul_le_mul (lip x hx y hy) (major y) (norm_nonneg _) (by positivity)))
    apply (mul_le_mul dd pw (norm_nonneg _) (norm_nonneg _)).trans
    unfold jetKernelCost
    linarith only [mul_nonneg dp (mul_nonneg gy (abs_nonneg (κ (x-y))))]
  · have e := reflected_kernel_deriv hs x y v
    rw [fderiv_of_notMem_tsupport ℝ (mt (@sub y) hy),_root_.zero_apply] at e
    rw [neg_eq_zero.mp e.symm,norm_zero,zero_mul]
    exact mul_nonneg dp (mul_nonneg gy (nn _))

theorem triple_forced_cost (hw : Integrable w windowHaar) (mw : MemLp w 2 windowHaar)
    (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (dp : 0 ≤ D)
    (lip : ∀ x ∈ S, ∀ y ∈ S, ‖P x - P y‖ ≤ D*‖x-y‖)
    (df : ∀ x ∈ S, DifferentiableAt ℝ P x) (bd : ∀ x ∈ S, ∀ v : C2, ‖v‖ ≤ 1 → ‖fderiv ℝ P x v‖ ≤ D)
    (mg : MemLp G 2 windowHaar) (major : ∀ y, ‖w y‖ ≤ G y)
    (fe : ∀ j, MemLp (f j) 2 windowHaar ∧ EqOn (f j) (fun y => P y (w y) j.1 j.2) S)
    {x v : C2} (hx : x ∈ S) (hv : ‖v‖ ≤ 1) (sub : tsupport (fun y => κ (x-y)) ⊆ S)
    (fb : ∀ j, |chartMollify (f j) (jetKernelDir κ v) x| ≤
      sourceConstant * chartMollify G (jetKernelCost κ) x) :
    tripleCost P (smoothTriple w κ) v x ≤
      ((2*D+sourceConstant)^2+1) * (chartMollify G (jetKernelCost κ) x)^2 := by
  let W := smoothTriple w κ
  let T := chartMollify G (jetKernelCost κ) x
  obtain ⟨ct,cp,nn⟩ := jetKernelCost_properties hs hc
  have m : ‖W x‖ ≤ T := (smoothTriple_bound hw hs hc x).trans ((le_abs_self _).trans
    (chartMollify_compare mw.norm mg (fun y => by rw [abs_norm]; exact major y)
      ct cp ct cp (fun y => (abs_of_nonneg (nn y)).le) x))
  have tn := (norm_nonneg _).trans m
  have sn := sourceConstant_nonneg
  have e : ‖P x (fderiv ℝ W x v)‖ ≤ (D+sourceConstant)*T := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    let j := (i,k)
    rw [add_mul]
    apply (norm_le_norm_sub_add _ (chartMollify (f j) (jetKernelDir κ v) x)).trans
    exact add_le_add (triple_forced_symbol hw hs hc dp lip mg major fe hx hv sub j)
      (by rw [Real.norm_eq_abs]; exact fb j)
  have a : ‖fderiv ℝ P x v (W x)‖ ≤ D*T :=
    ((fderiv ℝ P x v).le_opNorm _).trans (mul_le_mul
      (bd x hx v hv) m (norm_nonneg _) dp)
  have z : ‖fderiv ℝ (fun y => P y (W y)) x v‖ ≤ (2*D+sourceConstant)*T := by
    have dw := (smoothTriple_regular hw.locallyIntegrable hs hc).differentiable (by simp) x
    rw [fderiv_clm_apply (df x hx) dw]
    simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
    apply (norm_add_le _ _).trans
    linarith only [e,a]
  unfold tripleCost
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) z 2)
    (pow_le_pow_left₀ (norm_nonneg _) m 2)).trans_eq (by unfold T;ring)


end Ricci5.Kummer.Forms.IndependentMarking
