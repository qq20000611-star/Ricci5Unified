import Ricci5.EguchiHansonPeriodMass
import Ricci5.ProjectedForcing
import Ricci5.MomentEvolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Material L² representatives for the three normalized model modes, and the
finite-dimensional projection on any slice compared with these representatives. -/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Operator ContDiff
namespace Ricci5.EguchiHanson.PeriodForm
open Ricci5.PeriodMoments Ricci5.PeriodMoments.QuaternionFrame

abbrev RadialSpace (a : ℝ) := Lp Columns 2 (volume.restrict (Ioi a))

/-- Absorb the square root of the normalized angular volume into the material test field. -/
def materialMode (a : ℝ) (i : Fin 3) (r : ℝ) : Columns :=
  (Real.sqrt (Real.pi^2*r^3/a^4) * (a/r)^4) • mode i (frame 3)

theorem materialMode_inner {a r : ℝ} (ha : 0 < a) (hr : a < r) (i j : Fin 3) :
    ⟪materialMode a i r, materialMode a j r⟫_ℝ = if i=j then radialEnergy a r else 0 := by
  have hrpos := ha.trans hr
  have hs := Real.sq_sqrt (show 0 ≤ Real.pi^2*r^3/a^4 by positivity)
  simp only [materialMode, real_inner_smul_left, real_inner_smul_right, mode_inner, frame_norm_sq]
  by_cases h : i=j
  · rw [if_pos h, if_pos h]
    unfold radialEnergy
    have hd : Real.sqrt (Real.pi^2*r^3/a^4) * Real.sqrt (Real.pi^2*r^3/a^4) =
        Real.pi^2*r^3/a^4 := by simpa only [sq] using hs
    calc
      _ = (Real.sqrt (Real.pi^2*r^3/a^4) * Real.sqrt (Real.pi^2*r^3/a^4))*(4*(a/r)^8) := by ring
      _ = _ := by rw [hd]; norm_num [zpow_neg]; field_simp [ha.ne',hrpos.ne']
  · simp [h]

/-- Independent scalar cutoffs on the physical radius, bounded on the open model end. -/
structure RadialCutoff (a : ℝ) where
  val : ℝ → ℝ
  measurable : Measurable val
  range : ∀ r ∈ Ioi a, val r ∈ Icc 0 1

def RadialCutoff.one (a : ℝ) : RadialCutoff a :=
  ⟨fun _ => 1, measurable_const, fun _ _ => ⟨by norm_num, le_rfl⟩⟩

/-- An annular cutoff with plateau [2a,3a] and support in (3a/2,7a/2). -/
def shellBump {a : ℝ} (ha : 0 < a) : ContDiffBump (5*a/2) :=
  ⟨a/2, a, by linarith, by linarith⟩

def shellCutoff {a : ℝ} (ha : 0 < a) : RadialCutoff a :=
  ⟨shellBump ha, (shellBump ha).continuous.measurable,
    fun _ _ => ⟨(shellBump ha).nonneg, (shellBump ha).le_one⟩⟩

theorem shellCutoff_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (shellCutoff ha).val :=
  (shellBump ha).contDiff

theorem shellCutoff_one {a r : ℝ} (ha : 0 < a) (hr : r ∈ Icc (2*a) (3*a)) :
    (shellCutoff ha).val r = 1 := by
  apply (shellBump ha).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(a/2) ≤ r - 5*a/2 ∧ r - 5*a/2 ≤ a/2
  constructor <;> linarith [hr.1, hr.2]

theorem shellCutoff_zero {a r : ℝ} (ha : 0 < a) (hr : r ≤ 3*a/2 ∨ 7*a/2 ≤ r) :
    (shellCutoff ha).val r = 0 := by
  apply (shellBump ha).zero_of_le_dist
  change a ≤ dist r (5*a/2)
  rw [Real.dist_eq, le_abs]
  rcases hr with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem materialMode_memLp {a : ℝ} (ha : 0 < a) (cut : RadialCutoff a) (i : Fin 3) :
    MemLp (fun r => cut.val r • materialMode a i r) 2 (volume.restrict (Ioi a)) := by
  have hweight : Measurable (fun r : ℝ => Real.sqrt (Real.pi^2*r^3/a^4) * (a/r)^4) := by fun_prop
  have hmode : AEStronglyMeasurable (materialMode a i) (volume.restrict (Ioi a)) :=
    hweight.aestronglyMeasurable.smul aestronglyMeasurable_const
  have hmeas := cut.measurable.aestronglyMeasurable.smul hmode
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  apply (radialEnergy_integrable ha).mono' (hmeas.norm.pow 2)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
  have he : ‖materialMode a i r‖^2 = radialEnergy a r := by
    simpa [real_inner_self_eq_norm_sq] using materialMode_inner ha hr i i
  have hnn : 0 ≤ radialEnergy a r := he ▸ sq_nonneg _
  obtain ⟨hl,hu⟩ := cut.range r hr
  change |‖cut.val r • materialMode a i r‖^2| ≤ radialEnergy a r
  rw [abs_of_nonneg (sq_nonneg _), norm_smul, mul_pow, he, Real.norm_eq_abs, abs_of_nonneg hl]
  calc
    _ ≤ 1 * radialEnergy a r := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]) hnn
    _ = _ := one_mul _

def materialLp {a : ℝ} (ha : 0 < a) (cut : RadialCutoff a) (i : Fin 3) : RadialSpace a :=
  (materialMode_memLp ha cut i).toLp _

/-- The mixed L² matrix of the actual representatives agrees with the radial integral. -/
theorem materialLp_matrix {a : ℝ} (ha : 0 < a) (cut : RadialCutoff a) :
    pairingMatrix (materialLp ha (.one a)) (materialLp ha cut) =
      radialModelMass a cut.val • (1 : PeriodMatrix) := by
  ext i j
  change ⟪materialLp ha (.one a) i, materialLp ha cut j⟫_ℝ = _
  rw [L2.inner_def]
  have hx : (fun r => ⟪materialLp ha (.one a) i r, materialLp ha cut j r⟫_ℝ) =ᵐ[volume.restrict (Ioi a)]
      fun r => cut.val r * (if i=j then radialEnergy a r else 0) := by
    filter_upwards [(materialMode_memLp ha (.one a) i).coeFn_toLp,
      (materialMode_memLp ha cut j).coeFn_toLp, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi]
      with r hq hm hr
    change (materialLp ha (.one a) i) r = (1:ℝ) • materialMode a i r at hq
    change (materialLp ha cut j) r = cut.val r • materialMode a j r at hm
    rw [hq, hm, one_smul, real_inner_smul_right, materialMode_inner ha hr]
  rw [integral_congr_ae hx]
  by_cases h : i=j <;> simp [h, radialModelMass]

theorem materialLp_norm_one {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    ‖materialLp ha (.one a) i‖ = Real.pi := by
  have h := congrArg (fun A : PeriodMatrix => A i i) (materialLp_matrix ha (.one a))
  change ⟪materialLp ha (.one a) i, materialLp ha (.one a) i⟫_ℝ =
    (radialModelMass a (fun _ => 1) • (1 : PeriodMatrix)) i i at h
  simp only [radialModelMass_one ha, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, real_inner_self_eq_norm_sq] at h
  nlinarith [Real.pi_pos, norm_nonneg (materialLp ha (.one a) i)]

theorem materialLp_norm_le {a : ℝ} (ha : 0 < a) (cut : RadialCutoff a) (i : Fin 3) :
    ‖materialLp ha cut i‖ ≤ Real.pi := by
  rw [← materialLp_norm_one ha i]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(materialMode_memLp ha cut i).coeFn_toLp, (materialMode_memLp ha (.one a) i).coeFn_toLp,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hcut hone hr
  change (materialLp ha cut i) r = cut.val r • materialMode a i r at hcut
  change (materialLp ha (.one a) i) r = (1:ℝ) • materialMode a i r at hone
  rw [hcut, hone, one_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (cut.range r hr).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut.range r hr).2

/-- Angularly constant representatives lift isometrically into the full tensor field space.
Angular perturbations in the target can be arbitrary. The volume of the whole link
has already been included in the material density. -/
abbrev CapSpace (a : ℝ) {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) :=
  Lp Columns 2 ((volume.restrict (Ioi a)).prod ν)

def angularLift (a : ℝ) {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    RadialSpace a →ₗᵢ[ℝ] CapSpace a ν :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst (μ := volume.restrict (Ioi a)) (ν := ν))

/-- Pairwise Cauchy–Schwarz errors between two families and their material models. -/
def MaterialComparison {a : ℝ} (ha : 0 < a) (cut : RadialCutoff a)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : RadialSpace a →ₗᵢ[ℝ] H) (q m : Fin 3 → H) : Prop :=
  ∀ i j, ‖q i - J (materialLp ha (.one a) i)‖ * ‖m j‖ +
    ‖J (materialLp ha (.one a) i)‖ * ‖m j - J (materialLp ha cut j)‖ ≤ shellMass/6

/-- A scale-independent absolute tolerance for each of the six material fields. -/
theorem materialComparison_of_norm_errors {a : ℝ} (ha : 0 < a) (cut : RadialCutoff a)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : RadialSpace a →ₗᵢ[ℝ] H) (q m : Fin 3 → H)
    (hq : ∀ i, ‖q i - J (materialLp ha (.one a) i)‖ ≤ Real.pi/256)
    (hm : ∀ j, ‖m j - J (materialLp ha cut j)‖ ≤ Real.pi/256) :
    MaterialComparison ha cut J q m := by
  intro i j
  have hv : ‖J (materialLp ha cut j)‖ ≤ Real.pi := by
    rw [J.norm_map]
    exact materialLp_norm_le ha cut j
  have hu : ‖J (materialLp ha (.one a) i)‖ = Real.pi := by
    rw [J.norm_map, materialLp_norm_one ha]
  have hmj : ‖m j‖ ≤ Real.pi/256 + Real.pi := calc
    _ = ‖(m j - J (materialLp ha cut j)) + J (materialLp ha cut j)‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hm j) hv)
  rw [hu]
  calc
    _ ≤ (Real.pi/256)*(Real.pi/256+Real.pi) + Real.pi*(Real.pi/256) :=
      add_le_add (mul_le_mul (hq i) hmj (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (hm j) Real.pi_pos.le)
    _ ≤ shellMass/6 := by unfold shellMass; nlinarith [sq_nonneg Real.pi]

/-- A sufficient L² comparison on a common material Hilbert space. Its numerical
threshold and inverse bound are independent of a. The fields need not be radial. -/
theorem inverse_of_material_error {a : ℝ} (ha : 0 < a) (cut : RadialCutoff a)
    (hs : ∀ r ∈ Ioc (2*a) (3*a), cut.val r = 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : RadialSpace a →ₗᵢ[ℝ] H) (q m : Fin 3 → H)
    (err : MaterialComparison ha cut J q m) :
    (pairingMatrix q m).det ≠ 0 ∧ ‖(pairingMatrix q m)⁻¹‖ ≤ 2/shellMass := by
  let u := fun i => J (materialLp ha (.one a) i)
  let v := fun j => J (materialLp ha cut j)
  have hgram : pairingMatrix u v = pairingMatrix (materialLp ha (.one a)) (materialLp ha cut) := by
    ext i j
    exact J.inner_map_map _ _
  have hmass := radialModelMass_lower ha cut.measurable cut.range hs
  apply inverse_near_scalar (s := radialModelMass a cut.val) _ shellMass_pos hmass
  rw [← materialLp_matrix ha cut, ← hgram, norm_sub_rev]
  have he := pairing_norm_difference q m u v (div_nonneg shellMass_pos.le (by norm_num)) err
  linarith

/-- The corrected forcing has zero moment for arbitrary angular perturbations.
No determinant or matrix equation is assumed. -/
theorem projected_forcing_on_cap {a : ℝ} (ha : 0 < a) (cut : RadialCutoff a)
    (hs : ∀ r ∈ Ioc (2*a) (3*a), cut.val r = 1)
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    (q m : Fin 3 → CapSpace a ν)
    (err : MaterialComparison ha cut (angularLift a ν) q m)
    (f : CapSpace a ν) :
    let A := pairingMatrix q m
    testMap q (projected q m f) = 0 ∧
    ‖multipliers A (testMap q f)‖ ≤ (2/shellMass)*‖testMap q f‖ ∧
    ∀ v : Coeff, testMap q (f+synthesize m v) = 0 → v = multipliers A (testMap q f) := by
  obtain ⟨hdet,hbound⟩ := inverse_of_material_error ha cut hs (angularLift a ν) q m err
  exact ⟨test_projected hdet f, (multipliers_norm _ _).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)), fun _ h => multipliers_unique hdet f h⟩

/-- The explicit smooth reference cutoff gives a projection at every positive scale. -/
theorem reference_projected_forcing {a : ℝ} (ha : 0 < a)
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (f : CapSpace a ν) :
    let q := fun i => angularLift a ν (materialLp ha (.one a) i)
    let m := fun j => angularLift a ν (materialLp ha (shellCutoff ha) j)
    let coeff := multipliers (pairingMatrix q m) (testMap q f)
    testMap q (projected q m f) = 0 ∧ ‖coeff‖ ≤ (2/shellMass)*‖testMap q f‖ ∧
      ∀ v : Coeff, testMap q (f+synthesize m v) = 0 → v = coeff := by
  apply projected_forcing_on_cap ha (shellCutoff ha)
    (fun _ h => shellCutoff_one ha ⟨h.1.le,h.2⟩) ν
  intro i j
  simp only [sub_self, norm_zero, zero_mul, mul_zero, zero_add]
  exact div_nonneg shellMass_pos.le (by norm_num)

/-- On any compared slice, the phase equation removes all residual multipliers. -/
theorem eliminate_on_cap {a : ℝ} (ha : 0 < a) (cut : RadialCutoff a)
    (hs : ∀ r ∈ Ioc (2*a) (3*a), cut.val r = 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : RadialSpace a →ₗᵢ[ℝ] H) (q m : Fin 3 → H)
    (err : MaterialComparison ha cut J q m)
    {P : Type*} [AddGroup P] (D : P → Coeff) {ξ μ : P} {F Λ : Coeff} {residual : H}
    (hres : residual = synthesize m Λ) (hproj : testMap q residual = D (ξ+μ)-F)
    (hzero : μ = 0) (hphase : D ξ = F) : Λ = 0 ∧ residual = 0 :=
  eliminate q m (inverse_of_material_error ha cut hs J q m err).1 D hres hproj hzero hphase

end Ricci5.EguchiHanson.PeriodForm
