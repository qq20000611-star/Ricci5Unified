import Ricci5.KummerFirstOrderMollify

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A common scalar majorant for all components of the regularized system. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open scoped Convolution
open ContinuousLinearMap MeasureTheory.Measure

def jetEnvelope (w q : ChartVector) (x : C2) :=
  (∑ j, |w j x|) + ∑ j, |q j x|

theorem envelope_bounds (w q : ChartVector) (j : Fin 4) (x : C2) :
    |w j x| ≤ jetEnvelope w q x ∧ |q j x| ≤ jetEnvelope w q x := by
  have a (v : ChartVector) : |v j x| ≤ ∑ i, |v i x| :=
    Finset.single_le_sum (f:=fun i => |v i x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have nn (v : ChartVector) : 0 ≤ ∑ i, |v i x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact ⟨(a w).trans (le_add_of_nonneg_right (nn q)),(a q).trans (le_add_of_nonneg_left (nn w))⟩

theorem CompactMatrixSystem.envelope_L2 {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K) :
    MemLp (jetEnvelope w q) 2 windowHaar := by
  have e (v : ChartVector) (hv : ∀ j, MemLp (v j) 2 windowHaar) :
      MemLp (fun x => ∑ j, |v j x|) 2 windowHaar := by
    apply memLp_finsetSum
    intro j _
    simpa only [Real.norm_eq_abs] using (hv j).norm
  exact (e w fun j => (h.unknown j).1).add (e q fun j => (h.source j).1)

theorem chartMollify_compare {v w κ ρ : C2 → ℝ}
    (hv : MemLp v 2 windowHaar) (hw : MemLp w 2 windowHaar) (bd : ∀ y, |v y| ≤ w y)
    (hs : Continuous κ) (hc : HasCompactSupport κ) (ls : Continuous ρ)
    (lc : HasCompactSupport ρ) (kl : ∀ y, |κ y| ≤ ρ y) (x : C2) :
    |chartMollify v κ x| ≤ chartMollify w ρ x := by
  have iv := chartMollify_int (hv.locallyIntegrable (by norm_num)) hs hc x
  have iw := chartMollify_int (hw.locallyIntegrable (by norm_num)) ls lc x
  rw [chartMollify_eval,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono iv.norm iw
  intro y
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (bd y) (kl _) (abs_nonneg _) ((abs_nonneg _).trans (bd y))

theorem CompactMatrixSystem.coeff_max {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K) :
    ∃ D : Fin 4 → JetIndex → ℝ, (∀ k d, 0 ≤ D k d) ∧
      ∀ k d x, ‖fderiv ℝ (fun y => A y k d) x‖ ≤ D k d := by
  have b (k) (d) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖fderiv ℝ (fun y => A y k d) x‖ ≤ L := by
    have e := (h.smooth_entry k d).continuous_fderiv (by simp)
    obtain ⟨l,hl⟩ := h.compact.isCompact.exists_bound_of_continuousOn e.continuousOn
    refine ⟨max l 0,le_max_right _ _,?_⟩
    intro x
    by_cases hx : x ∈ tsupport A
    · exact (hl x hx).trans (le_max_left _ _)
    have ez : (fun y => A y k d) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
      change A z = 0 at hz
      simp [hz]
    rw [ez.fderiv_eq]
    simp
  choose D nn bd using b
  exact ⟨D,nn,bd⟩

def jetMajor (D : Fin 4 → JetIndex → ℝ) (k : Fin 4) :=
  (∑ d, D k d * ‖tangentBasis d.1‖) + 1


theorem CompactMatrixSystem.mollified_bounds {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K)
    {D : Fin 4 → JetIndex → ℝ} (hd : ∀ k d, 0 ≤ D k d)
    (bd : ∀ k d x, ‖fderiv ℝ (fun y => A y k d) x‖ ≤ D k d)
    {κ : C2 → ℝ} (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (x : C2) (k : Fin 4) :
    |valueAt (mollifiedVector w κ) x k| ≤ chartMollify (jetEnvelope w q) (jetKernelCost κ) x ∧
    |divergenceRows A (mollifiedVector w κ) x k| ≤
      jetMajor D k * chartMollify (jetEnvelope w q) (jetKernelCost κ) x := by
  obtain ⟨cs,cc,nn⟩ := jetKernelCost_properties hs hc
  have kl (z : C2) : |κ z| ≤ jetKernelCost κ z :=
    le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨chartMollify_compare (h.unknown k).1 h.envelope_L2
    (fun y => (envelope_bounds w q k y).1) hs.continuous hc cs cc kl x,?_⟩
  rw [h.mollified_divergence hs hc]
  apply (abs_sub _ _).trans
  unfold jetMajor
  rw [add_mul,one_mul,Finset.sum_mul]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    (chartMollify_compare (h.source k).1 h.envelope_L2
      (fun y => (envelope_bounds w q k y).2) hs.continuous hc cs cc kl x)
  apply Finset.sum_le_sum
  intro d _
  have hw : MemLp (fun y => |w d.2 y|) 2 windowHaar := by
    simpa only [Real.norm_eq_abs] using (h.unknown d.2).1.norm
  apply (jet_commutator_bound (h.smooth_entry k d) (h.unknown d.2).1 hs hc
    (hd k d) (bd k d) (tangentBasis d.1) x).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hd k d) (norm_nonneg _))
  apply (le_abs_self _).trans
  apply chartMollify_compare hw h.envelope_L2 _ cs cc cs cc _ x
  · intro y
    rw [abs_abs]
    exact (envelope_bounds w q d.2 y).1
  · intro y
    exact (abs_of_nonneg (nn y)).le

theorem realEnergy_majorized {p r : Fin 4 → ℝ} {z : ℝ}
    (h : ∀ i, |p i| ≤ r i * z) : realEnergy p ≤ realEnergy r * z^2 := by
  rw [realEnergy,realEnergy,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_pow,←sq_abs (p i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- The bound depends on the system and on a single mass bound, uniformly in the kernel. -/
theorem CompactMatrixSystem.uniform_energy {A : C2 → SystemMatrix} {w q : ChartVector}
    {V : Set C2} {K : ℝ} (h : CompactMatrixSystem A w q V K) {m : ℝ} (hp : 0 < m) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ κ : C2 → ℝ, ContDiff ℝ ∞ κ → HasCompactSupport κ →
      (∫ z, jetKernelCost κ z ∂windowHaar) ≤ m → LocalJetTest (mollifiedVector w κ) V →
      (∫ x, realEnergy (firstJetAt (mollifiedVector w κ) x) ∂windowHaar) ≤ L := by
  obtain ⟨D,hd,bd⟩ := h.coeff_max
  let b := m^2 * ∫ x, jetEnvelope w q x ^ 2 ∂windowHaar
  let r : Fin 4 → ℝ := fun _ => 1
  let L := K * (realEnergy (jetMajor D) * b + realEnergy r * b)
  refine ⟨max L 0,le_max_right _ _,?_⟩
  intro κ hs hc hm ht
  obtain ⟨cs,cc,nn⟩ := jetKernelCost_properties hs hc
  obtain ⟨iz,ez⟩ := chartMollify_young h.envelope_L2 cs cc nn hm hp
  let Z := chartMollify (jetEnvelope w q) (jetKernelCost κ)
  have est (f : C2 → Fin 4 → ℝ) (g : Fin 4 → ℝ)
      (hi : Integrable (fun x => realEnergy (f x)) windowHaar)
      (he : ∀ x i, |f x i| ≤ g i * Z x) :
      (∫ x, realEnergy (f x) ∂windowHaar) ≤ realEnergy g * b := by
    calc
      _ ≤ ∫ x, realEnergy g * (Z x)^2 ∂windowHaar :=
        integral_mono hi (iz.const_mul _) (fun x => realEnergy_majorized (he x))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ez (realEnergy_nonneg g)
  apply le_trans (h.estimate _ ht)
  apply le_trans _ (le_max_left L 0)
  apply mul_le_mul_of_nonneg_left _ h.positive.le
  apply add_le_add
  · exact est _ _ (ht.divergence_integrable (A:=A) (fun _ _ => h.smooth.contDiffAt))
      (fun x k => (h.mollified_bounds hd bd hs hc x k).2)
  · apply est _ r ht.value_integrable
    intro x k
    rw [show r k = 1 from rfl,one_mul]
    exact (h.mollified_bounds hd bd hs hc x k).1

end Ricci5.Kummer.Forms.IndependentMarking
