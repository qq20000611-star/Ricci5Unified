import Ricci5.KummerOrbitCoupledEnergy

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


local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool} {y : Resolved}
  {F : SurfaceFrame y} {A : Mat} {a K q D H : ℝ} {u : OrbitSeq}

def totalPf (B : ChartTriple) := ∑ i, formPf (B i)

theorem PointwiseSolution.frame_kernel (sol : M.PointwiseSolution A a K q D H u)
    (h : M.Realizes p s) (det : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (ha : 0 < a) (small : |K * gain a| ≤ 1/8) (hf : y ∈ F.index.active M.atlas.S)
    (B : ChartTriple) (ne : B ≠ 0)
    (ker : ∀ i j, (A *ᵥ M.pairRows F.index F.parameter.val (B i)) j +
      (framePair F (B i) (orbitLimit u F j) + framePair F (B j) (orbitLimit u F i))/2 = 0) :
    totalPf B < 0 := by
  let E := ∑ i, M.formEnergy F (B i)
  have ep : 0 < E := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact Finset.sum_pos' (fun _ _ => formEnergy_nonneg h hf _)
      ⟨i,Finset.mem_univ _,formEnergy_pos h hf hi⟩
  have sm (j) : M.formEnergy F (orbitLimit u F j) ≤ 1/64 := by
    apply (Finset.single_le_sum (f:=fun i => M.formEnergy F (orbitLimit u F i))
      (fun _ _ => formEnergy_nonneg h hf _) (Finset.mem_univ j)).trans
    have cv : AllFrames u := sol.convergence
    rw [cv.formEnergy_sum h hf]
    exact sol.density_small ha small y
  have mix (i j) : (framePair F (B i) (orbitLimit u F j))^2 ≤ E*(1/64) :=
    (formEnergy_cauchy h hf _ _).trans (mul_le_mul
      (Finset.single_le_sum (f:=fun k => M.formEnergy F (B k))
        (fun _ _ => formEnergy_nonneg h hf _) (Finset.mem_univ i))
      (sm j) (formEnergy_nonneg h hf _) ep.le)
  have l : A⁻¹ * A = 1 := by
    have e : A * (intersection p * Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans hn
    rw [Matrix.inv_eq_right_inv e]
    exact mul_eq_one_comm.mp e
  let R := fun i => M.pairRows F.index F.parameter.val (B i)
  have le (i) : rowSquare (R i) ≤ 3*(E*(1/64)) := by
    have b := normalizer_inverse_nonexpansive hn (A *ᵥ R i)
    rw [mulVec_mulVec,l,one_mulVec] at b
    apply b.trans
    have t (j) : (A *ᵥ R i) j * (A *ᵥ R i) j ≤ E*(1/64) := by
      have e : (A *ᵥ R i) j = -((framePair F (B i) (orbitLimit u F j) +
          framePair F (B j) (orbitLimit u F i))/2) := eq_neg_of_add_eq_zero_left (ker i j)
      rw [e]
      nlinarith only [mix i j,mix j i,sq_nonneg (framePair F (B i) (orbitLimit u F j) -
        framePair F (B j) (orbitLimit u F i))]
    rw [dotProduct,Fin.sum_univ_three]
    linarith only [t 0,t 1,t 2]
  let d := Complex.normSq F.index.areaCoefficient
  have dp : 0 < d := lt_of_le_of_ne (Complex.normSq_nonneg _)
    (right_ne_zero_of_mul (area_nonzero F.index)).symm
  have upper (i) : M.formEnergy F (B i) + formPf (B i)/d ≤ 12*(E*(1/64)) := by
    rw [formEnergy,framePair,cross_diagonal,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),
      sub_add_cancel]
    exact (mul_le_mul_of_nonneg_left (frameCoeff_bound (F:=F) h det (B i))
      (by norm_num : (0:ℝ) ≤ 2)).trans (by
        change 2 * (2 * rowSquare (R i)) ≤ _
        linarith only [le i])
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => upper i)
  rw [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at z
  change E + totalPf B / d ≤ (↑(3:ℕ):ℝ) * _ at z
  norm_num at z
  by_contra! hnz
  linarith only [z,ep,div_nonneg hnz dp.le]


abbrev CoupledRows := ChartTriple →L[ℝ] (Fin 3 → Period)

def coupledSymbol (W X : ChartTriple) : CoupledRows :=
  ContinuousLinearMap.pi fun j => (crossRow j).flip W + (2:ℝ)⁻¹ •
    ((crossRow j).flip X + crossRow j X)

theorem coupledSymbol_apply (W X Y : ChartTriple) (j : Fin 3) :
    coupledSymbol W X Y j = balanceVariation j W X 0 Y := by
  simp only [coupledSymbol,ContinuousLinearMap.pi_apply,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.flip_apply,balanceVariation,map_zero,_root_.zero_apply,add_zero,zero_add]

def coupledNegative (P : CoupledRows) := ∀ B, P B = 0 → B ≠ 0 → totalPf B < 0

theorem PointwiseSolution.coupled_negative (sol : M.PointwiseSolution A a K q D H u)
    (h : M.Realizes p s) (det : M.densityClose) (hn : A * intersection p * Aᵀ = 1)
    (ha : 0 < a) (small : |K * gain a| ≤ 1/8)
    (b : ModeSite) (act : b.active M) {x : C2} (hx : x ∈ modeBall) :
    coupledNegative (coupledSymbol (M.approximateTriple A b.i b.o b.r b.t x) (b.correction u x)) := by
  intro Y ker ne
  let z : b.i.domain := ⟨_,b.inside x hx⟩
  let F := b.i.atParam z
  have hf : b.i.param z ∈ b.i.active M.atlas.S := by
    rw [←b.i.chart_symm_param z];exact (act hx).2
  let B := fun i => liftTwo b.r⁻¹ b.t⁻¹ (Y i)
  have e (i) : liftTwo b.r b.t (B i) = Y i := by
    simpa only [inv_inv] using liftTwo_inverse (inv_pos.mpr b.hr) (inv_pos.mpr b.ht) (Y i)
  have nz : B ≠ 0 := by
    intro ez
    apply ne
    funext i
    rw [←e,ez,Pi.zero_apply,map_zero]
  have eq : totalPf B = totalPf Y := Finset.sum_congr rfl fun i _ =>
    pf_liftTwo (inv_pos.mpr b.hr) (inv_pos.mpr b.ht) _
  rw [←eq]
  apply sol.frame_kernel (F:=F) h det hn ha small hf B nz
  intro i j
  have k := congrFun (congrFun ker i) j
  rw [coupledSymbol_apply] at k
  simp only [balanceVariation,map_zero,_root_.zero_apply,add_zero,zero_add,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at k
  let W := M.axisField A F.index F.parameter.val
  let X := orbitLimit u F
  have c (l) : b.correction u x l = liftTwo b.r b.t (X l) :=
    (patchLimit_frame sol.convergence b.i b.o b.r b.t x z.property).2 l
  change formPfCross (Y i) (liftTwo b.r b.t (W j)) + (2:ℝ)⁻¹ *
    (formPfCross (Y i) (b.correction u x j) + formPfCross (b.correction u x i) (Y j)) = 0 at k
  rw [c,c,←e i,←e j,cross_liftTwo b.hr b.ht,cross_liftTwo b.hr b.ht,
    cross_liftTwo b.hr b.ht,cross_commute (X i)] at k
  change M.axisSymbol A F.index F.parameter.val (B i) j +
    (framePair F (B i) (X j) + framePair F (B j) (X i))/2 = 0
  rw [axisSymbol_eval,framePair,framePair,←add_div,div_right_comm,←add_div]
  exact div_eq_zero_iff.mpr (Or.inl (by change formPfCross (B i) (W j) + _ = _;linarith only [k]))

end Ricci5.Kummer.Forms.IndependentMarking
