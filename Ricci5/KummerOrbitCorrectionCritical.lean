import Ricci5.KummerOrbitResponseSplit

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

set_option synthInstance.maxHeartbeats 500000
local instance instCorrectionCriticalTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem uniform_correction_critical (C K : ℝ) {k D : ℝ} (hk : 0 < k) (hd : 1 ≤ D) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ R ∈ Ioc (0:ℝ) 1, ∀ (p u : Labels) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → M.densityClose → M.ShiftRegion k (D*R^8) R →
      ∀ (A : Mat), A * intersection (relativePeriod (R^8) p u) * Aᵀ = 1 →
      ∀ (g : GaugeMetric) (T : SmoothPotentialTriple → SmoothPotentialTriple),
      (∀ α, M.SolvesBalanceStep g A α (T α)) →
      (∀ n : ℕ, M.WeightedEnergyBall (R^8) K (T^[n] originTriple)) →
      ∀ v : OrbitSeq, (∀ n, v n = T^[n] originTriple) → AllFrames v →
      Integrable (fun y => criticalWeight (R^8) y * M.variationDensity v y) flatMeasure ∧
      (∫ y, criticalWeight (R^8) y * M.variationDensity v y ∂flatMeasure) ≤ U*(errorSize (R^8))^2 := by
  obtain ⟨B,bp,pos⟩ := uniform_first_critical C
  obtain ⟨L,lp,base⟩ := uniform_first_energy C
  have jp := shiftBudget_nonneg hd hk bp lp
  let U := 2*(B+shiftBudget D k B L)+8*K^4
  have up : 0 ≤ U := by unfold U; positivity
  refine ⟨U,up,?_⟩
  intro R hr p u s M h hm det reg A hn g T sol stay v ev hv
  have ap := pow_pos hr.1 8
  have a := pos R hr p u s M h hm det A hn g _ (sol originTriple)
  have b := base R hr p u s M h hm det A hn g _ (sol originTriple)
  have c := (round_absorption h hr.1 hk hd reg b a (M.actual_angular h _)).2
  have step (α β) (wa : M.WeightedEnergyBall (R^8) K α) (wb : M.WeightedEnergyBall (R^8) K β) :=
    (sol α).energy_contraction (sol β) h hn det (wa.uniform h ap) (wb.uniform h ap)
  have bound (n : ℕ) : M.criticalEnergy (R^8) (v n) ≤ U*(errorSize (R^8))^2 := by
    rw [ev]
    cases n with
    | zero => exact (M.critical_origin_le h ap).trans (mul_nonneg up (sq_nonneg _))
    | succ n =>
      rw [iterate_succ_apply']
      apply (critical_total_transfer h hr.1 step (stay n)).trans
      rw [M.critical_split h ap]
      have t := Real.rpow_le_one hr.1.le hr.2 (show (0:ℝ) ≤ 13/2 by norm_num)
      have z := mul_le_mul_of_nonneg_right t
        (show 0 ≤ 8*K^4*(errorSize (R^8))^2 by positivity)
      unfold U
      linarith only [a,c,z]
  let E := fun n y => criticalWeight (R^8) y * M.tripleEnergy (v n).val y
  have ei (n) : Integrable (E n) flatMeasure :=
    ((criticalWeight_cont ap).mul (M.total_continuous h (v n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have cv (y) : Tendsto (fun n => E n y) atTop
      (𝓝 (criticalWeight (R^8) y * M.variationDensity v y)) :=
    (((M.frameDensity_cont y).tendsto _).comp (hv (M.atlas.frame y)).limit).const_mul _
  exact (energy_fatou ei (fun _ y => mul_nonneg (criticalWeight_pos ap y).le
    (M.tripleEnergy_nonneg h _ _)) (Eventually.of_forall cv) bound).2


theorem PointwiseSolution.initial_energy {M : IndependentMarking} {A : Mat}
    {a K q D H : ℝ} {v : OrbitSeq} (sol : M.PointwiseSolution A a K q D H v)
    (zero : v 0 = originTriple) :
    Integrable (M.variationDensity v) flatMeasure ∧
    (∫ y, M.variationDensity v y ∂flatMeasure) ≤ D := by
  have e {y : Resolved} (F : SurfaceFrame y) : frameExact originTriple F = 0 := by
    funext i
    have l := exactTest_sub_frame (originTriple.property i) (originTriple.property i) F
    rw [sub_self,sub_self] at l
    exact l
  have h := (sol.energy.energy 0).2
  simp only [zero,e,sub_zero,pow_zero,one_mul] at h
  exact h

def correctionBudget (D k U L : ℝ) :=
  criticalRate D * U + 32 * D^(3/2:ℝ) * k^(-(3/8):ℝ) * (4*L)

theorem combine_row_mass {R k D U L : ℝ} (hr : 0 < R) (hk : 0 < k) (hd : 1 ≤ D)
    {f : Resolved → ℝ} (fi : Integrable f flatMeasure)
    (base : (∫ y, f y ∂flatMeasure) ≤ 4*(L*R^60))
    (wi : Integrable (fun y => criticalWeight (R^8) y * f y) flatMeasure)
    (crit : (∫ y, criticalWeight (R^8) y * f y ∂flatMeasure) ≤ U*(errorSize (R^8))^2) :
    Integrable (fun y => rowWeight D k R y * f y) flatMeasure ∧
    (∫ y, rowWeight D k R y * f y ∂flatMeasure) ≤ correctionBudget D k U L*(errorSize (R^8))^2 := by
  simp only [rowWeight,add_mul,mul_assoc]
  refine ⟨(wi.const_mul _).add (fi.const_mul _),?_⟩
  rw [integral_add (wi.const_mul _) (fi.const_mul _),integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left crit (criticalRate_pos hd).le)
    (mul_le_mul_of_nonneg_left base (exteriorRate_nonneg hr hk hd))).trans_eq
  unfold correctionBudget exteriorRate
  field_simp


theorem natural_correction_mass (C K L : ℝ) (lp : 0 ≤ L) {k D : ℝ}
    (hk : 0 < k) (hd : 1 ≤ D) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ R ∈ Ioc (0:ℝ) 1, ∀ (p u : Labels) (s : Tip → Bool)
      (M : IndependentMarking) (P : BackgroundScale) (T : SmoothPotentialTriple → SmoothPotentialTriple)
      {H θ J B Z F W Y Q : ℝ}, M.NaturalSolution P s p u R K L H θ J B Z F W Y Q T →
      (∀ b, magnitude (p b+u b) ≤ C) → M.ShiftRegion k (D*R^8) R →
      let v := fun n : ℕ => T^[n] originTriple
      Integrable (M.variationDensity v) flatMeasure ∧
      Integrable (fun y => rowWeight D k R y * M.variationDensity v y) flatMeasure ∧
      (∫ y, rowWeight D k R y * M.variationDensity v y ∂flatMeasure) ≤ N*(errorSize (R^8))^2 := by
  obtain ⟨U,up,est⟩ := uniform_correction_critical C K hk hd
  have dp := one_pos.trans_le hd
  have cp := criticalRate_pos hd
  refine ⟨correctionBudget D k U L,by unfold correctionBudget; positivity,?_⟩
  intro R hr p u s M P T H θ J B Z F W Y Q info hm reg
  obtain ⟨_,h,det,hn,_,sol,stay,_,_,pt,_⟩ := info
  obtain ⟨fi,base⟩ := pt.initial_energy rfl
  obtain ⟨wi,crit⟩ := est R hr p u s M h hm det reg _ hn (RealGeometry.smoothMetric P) T
    (fun α => (sol α _).mp rfl) stay _ (fun _ => rfl) (fun G => pt.convergence G)
  exact ⟨fi,combine_row_mass hr.1 hk hd fi base wi crit⟩

end Ricci5.Kummer.Forms.IndependentMarking
