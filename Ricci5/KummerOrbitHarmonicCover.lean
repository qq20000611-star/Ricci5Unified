import Ricci5.KummerOrbitHarmonicSpan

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
local instance instHarmonicCoverTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R : ℝ} {s : ModeSlice P R}
    {ι : Type} [Fintype ι] {b : ι → ModeSite} {V : Resolved → Two}

abbrev WindowForms (b : ι → ModeSite) := ∀ i, (b i).formsL2
abbrev WindowRows (b : ι → ModeSite) := ∀ i, (b i).rowsL2

def windowSpan (b : ι → ModeSite) (s : ModeSlice P R) (a : Tip) :
    Submodule ℝ (WindowForms b) where
  carrier := {X | ∃ V ∈ harmonicSpan P R a, ∀ i, (b i).stores s.M V (X i)}
  zero_mem' := by
    refine ⟨0,Submodule.zero_mem _,?_⟩
    intro i
    filter_upwards [Lp.coeFn_zero Two 2 (b i).windowMeasure] with y hy
    change (0 : (b i).formsL2) y = _
    rw [hy]
    simp [ModeSite.read,zoomField]
  add_mem' := by
    rintro X Y ⟨V,h,k⟩ ⟨U,g,l⟩
    exact ⟨V+U,Submodule.add_mem _ h g,fun i => (k i).add (l i)⟩
  smul_mem' := by
    rintro c X ⟨V,h,k⟩
    exact ⟨c • V,Submodule.smul_mem _ _ h,fun i => (k i).smul c⟩

theorem window_ltwo_norm {E α : Type} [NormedAddCommGroup E] [MeasurableSpace α] {μ : Measure α}
    (X : Lp E 2 μ) :
    ‖X‖^2 = ∫ y, ‖X y‖^2 ∂μ := by
  have nn : 0 ≤ ∫ y, ‖X y‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_def,(Lp.memLp X).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [←Real.sqrt_eq_rpow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt nn]

theorem window_rows_integral (cov : ∀ y, ∃ i, y ∈ (b i).window)
    (Y : WindowRows b)
    (read : ∀ i, ∀ᵐ y ∂(b i).windowMeasure, Y i y = s.rows V y) :
    ∃ f : Resolved → ℝ, Integrable f flatMeasure ∧
      (∀ᵐ y ∂flatMeasure, rowSquare (s.rows V y) ≤ f y) ∧
      (∫ y, f y ∂flatMeasure) ≤ (Fintype.card ι:ℝ) * (3 * ‖Y‖^2) := by
  classical
  let g := fun (i : ι) => (b i).window.indicator (fun y => 3 * ‖Y i y‖^2)
  have ig (i) : Integrable (g i) flatMeasure :=
    (integrable_indicator_iff (b i).open_window.measurableSet).mpr
      (((Lp.memLp (Y i)).integrable_norm_pow (by norm_num)).const_mul 3)
  refine ⟨fun y => ∑ i, g i y,integrable_finsetSum _ (fun i _ => ig i),?_,?_⟩
  · have h (i) := (ae_restrict_iff' (b i).open_window.measurableSet).mp (read i)
    filter_upwards [ae_all_iff.mpr h] with y hy
    obtain ⟨i,hi⟩ := cov y
    apply le_trans _ (Finset.single_le_sum (f:=fun j => g j y) (fun j _ =>
      indicator_nonneg (fun _ _ => by positivity) _) (Finset.mem_univ i))
    unfold g
    rw [indicator_of_mem hi,hy i hi]
    exact rowSquare_le fun j => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (s.rows V y) j
  · rw [integral_finsetSum _ (fun i _ => ig i)]
    have le (i) : (∫ y, g i y ∂flatMeasure) ≤ 3 * ‖Y‖^2 := by
      rw [show g i = _ from rfl,integral_indicator (b i).open_window.measurableSet,
        integral_const_mul,←window_ltwo_norm (Y i)]
      gcongr
      exact norm_le_pi_norm _ i
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => le i)


def windowConstant (ι : Type) [Fintype ι] (G : ℝ) :=
  Real.sqrt (G * (64/7 * ((Fintype.card ι:ℝ) * 3)) + 1)

def WindowControl (b : ι → ModeSite) (s : ModeSlice P R) (G : ℝ) : Prop :=
  ∀ i, ∀ V : Resolved → Two, ∀ y ∈ (b i).window,
    ‖(b i).read s.M V ((b i).coord y)‖^2 ≤ G * s.energy V y

theorem window_lower (cov : ∀ y, ∃ i, y ∈ (b i).window)
    {G : ℝ} (gp : 0 < G) (bd : WindowControl b s G)
    {a : Tip} (hv : V ∈ harmonicSpan P R a)
    (X : WindowForms b) (Y : WindowRows b)
    (store : ∀ i, (b i).stores s.M V (X i))
    (read : ∀ i, ∀ᵐ y ∂(b i).windowMeasure, Y i y = s.rows V y) :
    ‖X‖ ≤ windowConstant ι G * ‖Y‖ := by
  obtain ⟨f,hf,le,c⟩ := window_rows_integral cov Y read
  obtain ⟨iv,d⟩ := s.harmonic_span_estimate hv hf le
  have k : (∫ y, s.energy V y ∂flatMeasure) ≤ 64/7 * ((Fintype.card ι:ℝ) * (3 * ‖Y‖^2)) := by
    linarith only [d,c]
  unfold windowConstant
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply le_of_sq_le_sq _ (by positivity)
  rw [window_ltwo_norm,mul_pow,Real.sq_sqrt (by positivity)]
  have u := setIntegral_le_integral (s:=(b i).window) (iv.const_mul G)
    (Eventually.of_forall fun y => mul_nonneg gp.le (s.energy_nonneg V y))
  apply le_trans _ (u.trans _)
  · apply integral_mono_ae ((Lp.memLp (X i)).integrable_norm_pow (by norm_num))
      (iv.const_mul G).restrict
    filter_upwards [store i,ae_restrict_mem (b i).open_window.measurableSet] with y h hy
    rw [h]
    exact bd i V y hy
  · rw [integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left k gp.le,sq_nonneg ‖Y‖]



def windowDiagonal (E F : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] :
    (∀ i, E i →L[ℝ] F i) →L[ℝ] (∀ i, E i) →L[ℝ] (∀ i, F i) :=
  let L : (∀ i, E i →L[ℝ] F i) →ₗ[ℝ] (∀ i, E i) →L[ℝ] (∀ i, F i) := {
    toFun := fun A => ContinuousLinearMap.pi fun i =>
      (A i).comp (ContinuousLinearMap.proj i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have bd : ∀ A, ‖L A‖ ≤ 1 * ‖A‖ := by
    intro A
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro X
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact ((A i).le_opNorm (X i)).trans (mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ i)
      (norm_nonneg _) (norm_nonneg _))
  L.mkContinuous 1 bd


theorem windowDiagonal_smooth (E F : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {S : Set Labels} {g : Labels → ∀ i, E i →L[ℝ] F i} (dg : ContDiffOn ℝ ∞ g S) :
    ContDiffOn ℝ ∞ ((windowDiagonal E F) ∘ g) S :=
  (windowDiagonal E F).contDiff.comp_contDiffOn dg

variable {S : Set Labels} {t : Labels → ModeSlice P R}

theorem windows_smooth_operator (op : IsOpen S)
    (act : ∀ i, ∀ u ∈ S, (b i).active (t u).M)
    (reg : ∀ i, (b i).smoothTriple t S) :
    ∃ B : Labels → WindowForms b →L[ℝ] WindowRows b, ContDiffOn ℝ ∞ B S ∧
      ∀ u ∈ S, ∀ V X, (∀ i, (b i).stores (t u).M V (X i)) →
        ∀ i, ∀ᵐ y ∂(b i).windowMeasure, B u X i y = (t u).rows V y := by
  choose A d h using fun i => (b i).window_operator op (act i) (reg i)
  let g := fun u i => A i u
  have dg : ContDiffOn ℝ ∞ g S := contDiffOn_pi.mpr d
  refine ⟨_,windowDiagonal_smooth (fun i => (b i).formsL2) (fun i => (b i).rowsL2) dg,?_⟩
  intro u hu V X hx i
  exact h i u hu V (X i) (hx i)

end Ricci5.Kummer.Forms.IndependentMarking
