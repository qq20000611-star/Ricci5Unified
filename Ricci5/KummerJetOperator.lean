import Ricci5.KummerClassicalJet
import Ricci5.FibreDualSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The rough Laplacian of a covector is a linear function of its
ordinary second jet. This keeps the derivatives of the metric in
the coefficients, so they can be varied independently of the field. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice ChartCompactness
set_option synthInstance.maxSize 4096
local instance : NormedAddCommGroup FullJet := inferInstance
local instance : NormedSpace ℝ FullJet := inferInstance
local instance : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance
local notation "D" => partialDeriv
local notation "Γ" => christoffel
local notation "df" => fderiv ℝ

private def jetValue (j : I) : FullJet →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : E →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E _)

private def jetFirst (i j : I) : FullJet →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ E (Pi.single i 1 : E))).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def jetSecond (i k j : I) : FullJet →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ E (Pi.single k 1 : E))).comp
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (Pi.single i 1 : E)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

private def jetGrad (m : MetricField) (i j : I) (x : E) : FullJet →L[ℝ] ℝ :=
  jetFirst i j - ∑ l, Γ m x l i j • jetValue l

private def jetRemainder (m : MetricField) (i k j : I) (x : E) : FullJet →L[ℝ] ℝ :=
  ((∑ l, D (fun z => Γ m z l k j) i x • jetValue l) +
   ∑ l, Γ m x l k j • jetFirst i l) +
  (∑ l, Γ m x l i k • jetGrad m l j x) +
   ∑ l, Γ m x l i j • jetGrad m k l x

/-- A scaled row of the covector rough Laplacian on the space of jets. -/
def roughCLM (m : MetricField) (r : ℝ) (j : I) (x : E) : FullJet →L[ℝ] ℝ :=
  (∑ i, ∑ k, (r*(m x)⁻¹ i k) • jetSecond i k j) -
   ∑ i, ∑ k, (r*(m x)⁻¹ i k) • jetRemainder m i k j x

variable {m : MetricField} {v : E → E} {x : E}

private theorem jetValue_apply (v : E → E) (x : E) (j : I) :
    jetValue j (fullJet v x) = v x j := rfl

private theorem jetFirst_apply (h : ContDiffAt ℝ 2 v x) (i j : I) :
    jetFirst i j (fullJet v x) = D (entries v j) i x :=
  (linear_partial (ContinuousLinearMap.proj j : E →L[ℝ] ℝ)
    (h.differentiableAt (by norm_num)) i).symm

private theorem jetSecond_apply (h : ContDiffAt ℝ 2 v x) (i k j : I) :
    jetSecond i k j (fullJet v x) = D (D (entries v j) k) i x := by
  let T : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ E (Pi.single k 1 : E))
  have e : (fun y => T (df v y)) =ᶠ[𝓝 x] D (entries v j) k := by
    filter_upwards [h.eventually (by norm_num)] with y hy
    exact jetFirst_apply hy k j
  have d := (h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  exact (linear_partial T d i).symm.trans (partial_germ_eq e i)

private theorem jetGrad_apply (h : ContDiffAt ℝ 2 v x) (i j : I) :
    jetGrad m i j x (fullJet v x) = gradOne m v x i j := by
  simp only [jetGrad,sub_apply,sum_apply,
    smul_apply,smul_eq_mul,jetFirst_apply h,jetValue_apply]
  rfl

private theorem jetRemainder_apply (h : ContDiffAt ℝ 2 v x) (i k j : I) :
    jetRemainder m i k j x (fullJet v x) = remainder m v i k j x := by
  simp only [jetRemainder,add_apply,sum_apply,
    smul_apply,smul_eq_mul,jetFirst_apply h,jetValue_apply,
    jetGrad_apply h,remainder]

theorem roughCLM_apply (hm : RegularAt m x) (hv : ContDiffAt ℝ 2 v x) (r : ℝ) (j : I) :
    roughCLM m r j x (fullJet v x) = r * roughOne m v x j := by
  simp only [roughCLM,sub_apply,sum_apply,
    smul_apply,smul_eq_mul,jetSecond_apply hv,jetRemainder_apply hv]
  exact sub_eq_iff_eq_add.mpr (leading_eq hm (v:=v) (fun l => contDiffAt_pi.mp hv l) r j)

private theorem inv_entry_c2 (sm : ∀ i k, ContDiffAt ℝ 2 (fun y => m y i k) x)
    (det : (m x).det ≠ 0) (i k : I) : ContDiffAt ℝ 2 (fun y => (m y)⁻¹ i k) x := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  apply ((Bochner.det_c2 sm).inv det).mul
  apply Bochner.det_c2
  intro a b
  by_cases e : a = k
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne e]
    exact sm a b

theorem roughCLM_c1 (sm : ∀ i k, ContDiffAt ℝ (⊤ : ℕ∞) (fun y => m y i k) x)
    (det : (m x).det ≠ 0) (r : ℝ) (j : I) : ContDiffAt ℝ 1 (roughCLM m r j) x := by
  have inv := inv_entry_c2 (m:=m) (fun i k => (sm i k).of_le (by simp)) det
  have part (i k l : I) : ContDiffAt ℝ 2 (D (fun y => m y k l) i) x :=
    ((sm k l).fderiv_right (m:=2) (by simp)).clm_apply contDiffAt_const
  have gamma (l i k : I) : ContDiffAt ℝ 2 (fun y => Γ m y l i k) x :=
    contDiffAt_const.mul (ContDiffAt.sum (s:=Finset.univ) fun a _ =>
      (inv l a).mul (((part i k a).add (part k i a)).sub (part a i k)))
  have g (l i k : I) : ContDiffAt ℝ 1 (fun y => Γ m y l i k) x :=
    (gamma l i k).of_le (by norm_num)
  have dg (l i k a : I) : ContDiffAt ℝ 1 (D (fun y => Γ m y l i k) a) x :=
    ((gamma l i k).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have grad (i k : I) : ContDiffAt ℝ 1 (jetGrad m i k) x :=
    contDiffAt_const.sub (ContDiffAt.sum (s:=Finset.univ) fun l _ =>
      (g l i k).smul contDiffAt_const)
  have rem (i k : I) : ContDiffAt ℝ 1 (jetRemainder m i k j) x := by
    unfold jetRemainder
    apply ContDiffAt.add
    · apply ContDiffAt.add
      · apply ContDiffAt.add
        · exact ContDiffAt.sum fun l _ => (dg l k j i).smul contDiffAt_const
        · exact ContDiffAt.sum fun l _ => (g l k j).smul contDiffAt_const
      · exact ContDiffAt.sum fun l _ => (g l i k).smul (grad l j)
    · exact ContDiffAt.sum fun l _ => (g l i j).smul (grad k l)
  have a (i k : I) : ContDiffAt ℝ 1 (fun y => r*(m y)⁻¹ i k) x :=
    contDiffAt_const.mul ((inv i k).of_le (by norm_num))
  unfold roughCLM
  apply ContDiffAt.sub
  · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (a i k).smul contDiffAt_const
  · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (a i k).smul (rem i k)

end Ricci5.Kummer.Schauder.SecondOrder
