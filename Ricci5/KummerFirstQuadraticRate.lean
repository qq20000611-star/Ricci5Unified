import Ricci5.KummerPatchQuadraticRows
import Ricci5.KummerSeedSchauderRate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Nonlinear error of the actual first Poisson correction on the compact
resolution, including the exceptional curves. -/
noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

private theorem sign_abs (i : Fin 4) : |complexSign i|=1 := by
  fin_cases i <;> norm_num [complexSign]

theorem kahlerJet_abs {A : FormEntries} {B : ℝ} (hA : ∀ i j, |A i j|≤B) (i j : Fin 4) :
    |kahlerJet A i j|≤B := by
  rw [kahlerJet,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ |complexSign i * A (complexMate i) j| + |complexSign j * A (complexMate j) i| := abs_sub _ _
    _ ≤ B+B := by simpa only [abs_mul,sign_abs,one_mul] using add_le_add (hA (complexMate i) j) (hA (complexMate j) i)
    _ = _ := by ring

theorem entryPf_abs {A : FormEntries} {B : ℝ} (hB : 0≤B) (hA : ∀ i j, |A i j|≤B) :
    |entryPf A|≤3*B^2 := by
  have prod (i j k l : Fin 4) : |A i j*A k l|≤B^2 := by
    rw [abs_mul,pow_two]; exact mul_le_mul (hA _ _) (hA _ _) (abs_nonneg _) hB
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  linarith only [prod 0 1 2 3,prod 0 2 1 3,prod 0 3 1 2]

theorem marked_quadratic_bound {P : BackgroundScale} {δ α h A : ℝ} {c : LocalPatch}
    (ok : Admissible P h c) (hh : 0≤h) {x : E} (hx : x∈closedBall (0:E) (h/2))
    {y : Resolved} (atc : AtCoordinate P y x c) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (hA : 0≤A)
    (bd : GradientBound P δ α (scalarGradient P (fun z => (f z:ℂ))) c h A) :
    (scalarRowFactor P δ c)^2*P.relativeDensity y*|mongeDensity P f 0 y|≤3*A^2 := by
  have whole := closedBall_subset_closedBall (x:=(0:E)) (by linarith : h/2≤h) hx
  have id := congrArg abs (quadratic_row_sample (δ:=δ) ok whole atc hf)
  simp only [abs_mul,abs_of_nonneg (sq_nonneg (scalarRowFactor P δ c)),abs_of_pos (P.relativeDensity_positive y)] at id
  rw [←id]
  exact entryPf_abs hA (kahlerJet_abs (fun k l => (bd k l).1 x hx))

theorem scalarRowFactor_lower {P : BackgroundScale} {δ h : ℝ} (hδ : δ≤1) (ha : P.a≤1)
    {c : LocalPatch} (ok : Admissible P h c) : P.a^(1-δ)≤scalarRowFactor P δ c := by
  have powF {r : ℝ} (hr : 0<r) : r^2*multiplier r δ=r^(1-δ) := by
    rw [multiplier_eq hr,←Real.rpow_natCast r 2,←Real.rpow_add hr]
    congr 1; norm_num; ring
  cases c with
  | core b s p => exact (powF P.ha).ge
  | shell b s r p =>
    change _≤r^2*multiplier r δ
    rw [powF (P.ha.trans_le ok.1)]
    exact Real.rpow_le_rpow P.ha.le ok.1 (sub_nonneg.mpr hδ)
  | window t => exact Real.rpow_le_one P.ha.le ha (sub_nonneg.mpr hδ)

/-- The first step has a smaller unweighted error than the original
determinant defect, uniformly as the sixteen exceptional curves shrink. -/
theorem first_quadratic_rate {α : ℝ} (hα : 0<α) (hα' : α<1) :
    ∃ r K : ℝ, 0<r ∧ 0<K ∧ ∀ R∈Ioo (0:ℝ) r,
      ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
        ∀ [MeasurableSpace Resolved] (μ : Measure Resolved) [IsFiniteMeasure μ]
          [OpensMeasurableSpace Resolved] [Measure.IsOpenPosMeasure μ] {f : Resolved → ℝ},
          ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f → (∀ y, mongeLinear P f y=scalarSeed P μ y) →
          ∀ y, |mongeDensity P f 0 y|≤K*R^32 := by
  let δ : ℝ := -(1/4)
  obtain ⟨r,d,K₀,hr,hd,hC,sc⟩ := seed_schauder_rate (δ:=δ) (by norm_num [δ]) (by norm_num [δ]) hα hα'
  have ct : Continuous (fun R : ℝ => cutoffDerivativeBound/2*R^28) := by fun_prop
  have sm : ∀ᶠ R in 𝓝 (0:ℝ), cutoffDerivativeBound/2*R^28<1/2 :=
    ct.continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨r',hr',inc⟩ := Metric.mem_nhds_iff.mp sm
  refine ⟨min r (min r' 1),6*K₀^2,lt_min hr (lt_min hr' one_pos),by positivity,?_⟩
  intro R hR P ha hS _ μ _ _ _ f hf eqn y
  have pos := hR.1
  have sr := lt_min_iff.mp hR.2
  have smR := lt_min_iff.mp sr.2
  have se := inc (show R∈ball (0:ℝ) r' by simpa [Real.dist_eq,abs_of_pos pos] using smR.1)
  change cutoffDerivativeBound/2*R^28<1/2 at se
  have density : 1/2≤P.relativeDensity y := by
    have hb := (abs_le.mp (background_density_error P y)).1
    rw [seedError_eighth pos ha hS] at hb
    linarith
  obtain ⟨c,h,dh,_,ok,⟨x,hx,hit⟩,test⟩ := sc R ⟨pos,sr.1⟩ P ha hS y
  obtain ⟨_,der⟩ := test μ hf eqn
  have hh := hd.trans_le dh
  have ratio := marked_quadratic_bound ok hh.le (closedBall_subset_closedBall (by linarith : h/4≤h/2) hx) hit hf (by positivity) der
  have den := scalarRowFactor_lower (δ:=δ) (by norm_num [δ]) (ha ▸ pow_le_one₀ pos.le smR.2.le) ok
  have expo : P.a^(1-δ)=R^10 := by
    rw [ha,←Real.rpow_natCast R 8,←Real.rpow_mul pos.le]
    norm_num [δ]
  rw [expo] at den
  have sq : (R^10)^2≤(scalarRowFactor P δ c)^2 := pow_le_pow_left₀ (by positivity) den 2
  have both := mul_le_mul sq density (by norm_num : (0:ℝ)≤1/2) (sq_nonneg _)
  have bd := (mul_le_mul_of_nonneg_right both (abs_nonneg _)).trans ratio
  apply le_of_mul_le_mul_left (a:=R^20) _ (by positivity)
  calc
    R^20*|mongeDensity P f 0 y| = 2*((R^10)^2*(1/2)*|mongeDensity P f 0 y|) := by ring
    _ ≤ 2*(3*(K₀*R^26)^2) := mul_le_mul_of_nonneg_left bd (by norm_num)
    _ = R^20*(6*K₀^2*R^32) := by ring

end Ricci5.Kummer.Variational
