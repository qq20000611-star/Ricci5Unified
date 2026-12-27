import Ricci5.KummerOrbitExceptionalTestOrder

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

variable {F : ℕ → C2 → Two} {χ : C2 → ℝ} {n : ℕ} {D : ℝ}

def twoTests (L : Two →L[ℝ] ℝ) (F : ℕ → C2 → Two) : TestSequence :=
  fun k φ => ∫ x, L (F k x) * φ x ∂windowHaar

theorem twoTests_shift (L : Two →L[ℝ] ℝ) (i : Fin 4)
    (sm : ∀ k, ContDiff ℝ ∞ (F k) ∧ HasCompactSupport (F k))
    {X Y : ℕ → C2 → Two}
    (sx : ∀ k, ContDiff ℝ ∞ (X k) ∧ HasCompactSupport (X k))
    (sy : ∀ k, ContDiff ℝ ∞ (Y k) ∧ HasCompactSupport (Y k))
    (e : ∀ k, directionalTwo (tangentBasis i) (F k) = X k + Y k)
    (k : ℕ) (φ : C2 → ℝ) (hp : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ) :
    (twoTests L X + twoTests L Y) k φ = testShift (twoTests L F) i k φ := by
  let f := L ∘ F k
  let v := tangentBasis i
  have hs := L.contDiff.comp (sm k).1
  have hc := (sm k).2.comp_left (map_zero L)
  have mp : MemLp φ 2 windowHaar := hp.continuous.memLp_of_hasCompactSupport cp
  have mf : MemLp f 2 windowHaar := hs.continuous.memLp_of_hasCompactSupport hc
  have law := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=windowHaar) (f:=f) (g:=φ) (v:=v)
    ((chartDir_L2 hs hc v).integrable_mul mp) (mf.integrable_mul (chartDir_L2 hp cp v))
    (mf.integrable_mul mp) (fun x _ => hs.differentiable (by simp) x)
    (fun x _ => hp.differentiable (by simp) x)
  have it (Z : C2 → Two) (z : ContDiff ℝ ∞ Z ∧ HasCompactSupport Z) :
      Integrable (fun x => L (Z x) * φ x) windowHaar :=
    ((L.continuous.comp z.1.continuous).mul hp.continuous).integrable_of_hasCompactSupport cp.mul_left
  change (∫ x, L (X k x) * φ x ∂windowHaar) + (∫ x, L (Y k x) * φ x ∂windowHaar) =
    -(∫ x, f x * fderiv ℝ φ x v ∂windowHaar)
  rw [law,neg_neg,←integral_add (it _ (sx k)) (it _ (sy k))]
  apply integral_congr_ae
  filter_upwards with x
  rw [←add_mul,←map_add,←Pi.add_apply,←e,fderiv_comp x L.differentiableAt
    ((sm k).1.differentiable (by simp) x),L.fderiv]
  rfl

theorem UnitJets.shift {B : C2 → Two} (h : ∀ x ∈ closedBall (0:C2) 1, ContDiffAt ℝ ∞ B x)
    {m : ℕ} {E : ℝ} (bd : UnitJets B (m+1) E)
    (v : C2) : UnitJets (directionalTwo v B) m ((1+‖v‖)^2 * E) := by
  let d := 1+‖v‖
  have dp : 0 < d := by unfold d;positivity
  let w := d⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by
    rw [show w = d⁻¹ • v by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp),
      inv_mul_le_iff₀ dp,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have e : directionalTwo v B = (d • ContinuousLinearMap.id ℝ Two) ∘ directionalTwo w B := by
    funext x
    change fderiv ℝ B x v = d • fderiv ℝ B x (d⁻¹ • v)
    rw [map_smul,smul_inv_smul₀ dp.ne']
  intro l hs len
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (bd (w::l) (hs.cons hw) (by simpa using len)) (sq_nonneg d))
  rw [e,ballEnergy,ballEnergy,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  dsimp only
  rw [jet_linear l (d • ContinuousLinearMap.id ℝ Two) (show ContDiffAt ℝ ∞ (directionalTwo w B) x from jet_smooth [w] (h x hx))]
  change ‖d • jetList l (directionalTwo w B) x‖^2 = d^2 * ‖jetList l (directionalTwo w B) x‖^2
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem cut_test_order (L : Two →L[ℝ] ℝ)
    (sm : ∀ k, ∀ x ∈ closedBall (0:C2) 1, ContDiffAt ℝ ∞ (F k) x)
    (bd : ∀ k, UnitJets (F k) n D)
    (hs : ContDiff ℝ ∞ χ) (sub : tsupport χ ⊆ closedBall (0:C2) 1) :
    TestOrder n (twoTests L (fun k => χ • F k)) := by
  induction n generalizing F D χ with
  | zero =>
    have hk := isCompact_closedBall (0:C2) 1
    obtain ⟨C,bc⟩ := hk.exists_bound_of_continuousOn hs.continuous.continuousOn
    rw [TestOrder]
    refine ⟨(‖L‖*C)^2 * |D|,by positivity,?_⟩
    intro k φ hp cp
    let f := L ∘ (χ • F k)
    obtain ⟨ct,cs⟩ := mixed_cut_regular [] hs sub (sm k)
    have mf : MemLp f 2 windowHaar := L.lipschitzWith.comp_memLp (map_zero L)
      (ct.continuous.memLp_of_hasCompactSupport cs)
    apply (chart_cauchy mf (hp.continuous.memLp_of_hasCompactSupport cp)).trans
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((bd k [] (by simp [Short]) le_rfl).trans (le_abs_self D)) (sq_nonneg _))
    have ig : Integrable (fun x => f x ^ 2) windowHaar := by
      simp only [sq]; exact mf.integrable_mul mf
    have cm : ContinuousOn (F k) (closedBall (0:C2) 1) :=
      fun x hx => (sm k x hx).continuousAt.continuousWithinAt
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=closedBall (0:C2) 1)
      (fun x hx => by simp [f,image_eq_zero_of_notMem_tsupport (mt (@sub x) hx)]),
      ballEnergy,jetList,←integral_const_mul]
    apply setIntegral_mono_on ig.restrict
      (((cm.norm.pow 2).integrableOn_compact hk).const_mul _) hk.measurableSet
    intro x hx
    change f x ^ 2 ≤ (‖L‖*C)^2 * ‖F k x‖^2
    rw [←mul_pow,←sq_abs (f x),←Real.norm_eq_abs]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply (L.le_opNorm _).trans
    change ‖L‖ * ‖χ x • F k x‖ ≤ _
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bc x hx)
      (norm_nonneg (F k x))) (norm_nonneg L)
  | succ n ih =>
    have prev (k) : UnitJets (F k) n D := fun l s a => bd k l s (by omega)
    rw [TestOrder]
    refine ⟨ih sm prev hs sub,?_⟩
    intro i
    let v := tangentBasis i
    have ds (k) (x) (hx : x ∈ closedBall (0:C2) 1) :
        ContDiffAt ℝ ∞ (directionalTwo v (F k)) x := jet_smooth [v] (sm k x hx)
    have cs := chartDir_smooth hs v
    have sp := (tsupport_fderiv_apply_subset ℝ (f:=χ) v).trans sub
    have a := ih ds (fun k => (bd k).shift (sm k) v) hs sub
    have b := ih sm prev cs sp
    apply (a.add b).congr
    exact twoTests_shift L i (fun k => mixed_cut_regular [] hs sub (sm k))
      (fun k => mixed_cut_regular [] hs sub (ds k)) (fun k => mixed_cut_regular [] cs sp (sm k))
      (fun k => directional_cut hs sub (sm k) v)

end Ricci5.Kummer.Forms.IndependentMarking
