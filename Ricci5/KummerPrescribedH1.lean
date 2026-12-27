import Ricci5.KummerFirstOrderH1
import Ricci5.KummerPrescribedCoulomb

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Retain the prescribed periods, the same parameter ball and the same
Coulomb solutions while obtaining local H¹ for the actual one-forms. -/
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

open PeriodChart Metric Matrix

theorem augmented_chart_system (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) {g : GaugeMetric} {a : RealCovector} (ha : ChartLocallyL2 a)
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {u : Resolved → Period} (hu : SmoothRows u)
    {c : ℝ} {v : Period} (eq : M.WeakAugmented g a f u c v) : M.ChartSystem g a f u c v := by
  refine ⟨ha,?_⟩
  intro y F inst
  have cq : Continuous (fun z => (f z - c) * M.volumeFactor z) :=
    (hf.continuous.sub continuous_const).mul (M.volumeFactor_smooth h).continuous
  have sm : SmoothRows (u - M.basisTerm v) :=
    fun i => (hu i).sub (M.basisTerm_smooth h v i)
  exact ⟨M.scalar_to_chart eq.1 cq F,fun k => M.row_to_chart eq.2 sm k F⟩

theorem coulomb_chart_system (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) {g : GaugeMetric} {a : RealCovector} (ha : ChartLocallyL2 a)
    {u : Resolved → Period} (hu : SmoothRows u)
    (eq : M.WeakEquation u a) (gc : M.WeakCoulomb g a) : M.ChartSystem g a 0 u 0 0 := by
  have hf : ScalarSmoothOnK3 (0 : Resolved → ℝ) := contMDiff_const
  apply M.augmented_chart_system h (g:=g) ha hf hu (c:=0) (v:=0)
  have e : M.basisTerm 0 = 0 := by funext y; simp [basisTerm]
  exact ⟨(M.weak_scalar_zero g a).mpr gc,by rwa [e,sub_zero]⟩

theorem augmented_local_h1 (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) {g : GaugeMetric} {a : RealCovector} (ha : ChartLocallyL2 a)
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {u : Resolved → Period} (hu : SmoothRows u)
    {c : ℝ} {v : Period} (eq : M.WeakAugmented g a f u c v) : M.LocalChartH1 a := by
  exact M.chart_system_h1 h g hf hu (M.augmented_chart_system h ha hf hu eq)

theorem coulomb_local_h1 (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) {g : GaugeMetric} {a : RealCovector} (ha : ChartLocallyL2 a)
    {u : Resolved → Period} (hu : SmoothRows u)
    (eq : M.WeakEquation u a) (gc : M.WeakCoulomb g a) : M.LocalChartH1 a := by
  exact M.chart_system_h1 h g (f:=0) contMDiff_const hu (M.coulomb_chart_system h ha hu eq gc)

theorem prescribed_coulomb_regular (P₀ : IndependentMarking → RealCovector → Prop)
    (reg : ∀ (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}, M.Realizes p s →
      ∀ (g : GaugeMetric) {a : RealCovector} {f : Resolved → ℝ}, ScalarSmoothOnK3 f →
      ∀ {u : Resolved → Period}, SmoothRows u → ∀ {c : ℝ} {v : Period},
        M.ChartSystem g a f u c v → P₀ M a)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) (d/2),
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        (M u).Realizes (relativePeriod a p v) s ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ b side i, (∫ z : ℂ, (M u).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        ∀ g : GaugeMetric,
          (∀ f : Resolved → ℝ, ScalarSmoothOnK3 f → ∀ F : Resolved → Period, SmoothRows F →
            ∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure) (r : Probe),
              (M u).WeakAugmented g (weakForm P w - scalarDifferential P r.val)
                f F ((M u).scalarCoeff f) (harmonicCoeff (relativePeriod a p v) F) ∧
              P₀ (M u) (weakForm P w - scalarDifferential P r.val)) ∧
          (∀ F : Resolved → Period, SmoothRows F →
            ((∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure),
              (M u).WeakEquation F (weakForm P w) ∧ (M u).WeakCoulomb g (weakForm P w) ∧
              P₀ (M u) (weakForm P w)) ↔
                moment F = 0)) ∧
          ∀ α : Potentials, (∀ i, SmoothCovector (α i)) →
            ∃ (S : Fin 3 → Finset Probe) (w : ∀ i, ↥(S i) → Lp ℝ 2 flatMeasure),
              ∀ i, (M u).WeakEquation ((M u).balancedData A α i) (weakForm P (w i)) ∧
                (M u).WeakCoulomb g (weakForm P (w i)) ∧ P₀ (M u) (weakForm P (w i)) := by
  obtain ⟨r,d,hr,hd,fam⟩ := prescribed_coulomb_range hc hC
  refine ⟨r,d,hr,hd,?_⟩
  intro R hR p hp
  obtain ⟨s,M,P,fixed,sol⟩ := fam R hR p hp
  refine ⟨s,M,P,fixed,?_⟩
  intro u hu a v A
  obtain ⟨h,norm,per,get⟩ := sol u hu
  refine ⟨h,norm,per,?_⟩
  intro g
  obtain ⟨aug,range,bal⟩ := get g
  refine ⟨?_,?_,?_⟩
  · intro f hf F hF
    obtain ⟨S,w,z,eq⟩ := aug f hf F hF
    exact ⟨S,w,z,eq,reg (M u) h g hf hF ((M u).augmented_chart_system h ((weakForm_local_L2 P w).sub_smooth
      (scalarDifferential_smooth P z.property)) hf hF eq)⟩
  · intro F hF
    constructor
    · rintro ⟨S,w,eq,gc,_⟩
      exact (range F hF).mp ⟨S,w,eq,gc⟩
    · intro hz
      obtain ⟨S,w,eq,gc⟩ := (range F hF).mpr hz
      exact ⟨S,w,eq,gc,reg (M u) h g (f:=0) contMDiff_const hF
        ((M u).coulomb_chart_system h (weakForm_local_L2 P w) hF eq gc)⟩
  · intro α hα
    obtain ⟨S,w,prop⟩ := bal α hα
    refine ⟨S,w,?_⟩
    intro i
    obtain ⟨eq,gc⟩ := prop i
    have hs := contMDiff_pi_space.mp ((M u).balanced_smooth A hα i)
    exact ⟨eq,gc,reg (M u) h g (f:=0) contMDiff_const hs
      ((M u).coulomb_chart_system h (weakForm_local_L2 P (w i)) hs eq gc)⟩

theorem prescribed_coulomb_h1 {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ r d : ℝ, 0 < r ∧ 0 < d ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) (d/2),
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        (M u).Realizes (relativePeriod a p v) s ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ b side i, (∫ z : ℂ, (M u).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        ∀ g : GaugeMetric,
          (∀ f : Resolved → ℝ, ScalarSmoothOnK3 f → ∀ F : Resolved → Period, SmoothRows F →
            ∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure) (r : Probe),
              (M u).WeakAugmented g (weakForm P w - scalarDifferential P r.val)
                f F ((M u).scalarCoeff f) (harmonicCoeff (relativePeriod a p v) F) ∧
              (M u).LocalChartH1 (weakForm P w - scalarDifferential P r.val)) ∧
          (∀ F : Resolved → Period, SmoothRows F →
            ((∃ (S : Finset Probe) (w : ↥S → Lp ℝ 2 flatMeasure),
              (M u).WeakEquation F (weakForm P w) ∧ (M u).WeakCoulomb g (weakForm P w) ∧
              (M u).LocalChartH1 (weakForm P w)) ↔
                moment F = 0)) ∧
          ∀ α : Potentials, (∀ i, SmoothCovector (α i)) →
            ∃ (S : Fin 3 → Finset Probe) (w : ∀ i, ↥(S i) → Lp ℝ 2 flatMeasure),
              ∀ i, (M u).WeakEquation ((M u).balancedData A α i) (weakForm P (w i)) ∧
                (M u).WeakCoulomb g (weakForm P (w i)) ∧ (M u).LocalChartH1 (weakForm P (w i)) := by
  exact prescribed_coulomb_regular LocalChartH1 (fun M _ _ h g _ _ hf _ hu _ _ w =>
    M.chart_system_h1 h g hf hu w) hc hC

end Ricci5.Kummer.Forms.IndependentMarking
