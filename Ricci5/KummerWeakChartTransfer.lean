import Ricci5.KummerWeakChartTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A scalar transposed equation in all active charts, without differentiating
its L² coefficients. Both integrals use the same constant chart density. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

def ChartWeakIdentity (M : IndependentMarking) (i : ChartIndex) [Nonempty i.domain]
    (q : Resolved → ℝ) (A : C2 → ChartDual → ℝ) : Prop :=
  ∀ φ : C2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ M.chartPatch i →
    IntegrableOn (fun x => A x (fderiv ℝ φ x)) i.chart.target windowHaar ∧
    IntegrableOn (fun x => φ x * q (i.chart.symm x)) i.chart.target windowHaar ∧
    (∫ x in i.chart.target, A x (fderiv ℝ φ x) ∂windowHaar) =
      ∫ x in i.chart.target, φ x * q (i.chart.symm x) ∂windowHaar

theorem transport_weak_chart (M : IndependentMarking) {y : Resolved} (F : SurfaceFrame y)
    [Nonempty F.index.domain] (q : Resolved → ℝ) (hq : Continuous q)
    (T : Probe → Resolved → ℝ) (A : C2 → ChartDual → ℝ)
    (weak : ∀ r, Integrable (T r) flatMeasure ∧
      (∫ z, T r z ∂flatMeasure) = ∫ z, r.val z * q z ∂flatMeasure)
    (off : ∀ r z, z ∉ tsupport r.val → T r z = 0)
    (van : ∀ x, A x 0 = 0)
    (coord : ∀ (r : Probe) (x : C2), x ∈ M.chartPatch F.index →
      T r (F.chart.symm x) = A x (fderiv ℝ (inCoordinates F r.val) x)) :
    M.ChartWeakIdentity F.index q A := by
  intro φ hφ hc hs
  obtain ⟨r,sr,er⟩ := lift_chart_test F hφ hc (fun _ hx => (hs hx).1)
  have iq : Integrable (fun z => r.val z * q z) flatMeasure :=
    (r.property.continuous.mul hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨it,et⟩ := weak_chart_integral F.index (weak r).1 (fun z hz => off r z (fun a => hz (sr a)))
  obtain ⟨iv,ev⟩ := weak_chart_integral F.index iq (fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport (fun a => hz (sr a)),zero_mul])
  have ea : EqOn (T r ∘ F.chart.symm) (fun x => A x (fderiv ℝ φ x)) F.chart.target := by
    intro x hx
    have e : inCoordinates F r.val =ᶠ[𝓝 x] φ :=
      er.eventuallyEq_of_mem (F.chart.open_target.mem_nhds hx)
    by_cases hx' : x ∈ M.chartPatch F.index
    · exact (coord r x hx').trans (congrArg (A x) e.fderiv_eq)
    have hn : x ∉ tsupport φ := fun h => hx' (hs h)
    have z : φ =ᶠ[𝓝 x] fun _ => (0:ℝ) := notMem_tsupport_iff_eventuallyEq.mp hn
    have hz : F.chart.symm x ∉ tsupport r.val := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      have ct : Tendsto F.chart (𝓝 (F.chart.symm x)) (𝓝 x) := by
        simpa only [F.chart.right_inv hx] using (F.chart.continuousAt (F.chart.map_target hx)).tendsto
      filter_upwards [F.chart.open_source.mem_nhds (F.chart.map_target hx),
        ct.eventually (e.trans z)] with w hw ew
      change r.val (F.chart.symm (F.chart w)) = 0 at ew
      rw [F.chart.left_inv hw] at ew
      exact ew
    change T r (F.chart.symm x) = A x (fderiv ℝ φ x)
    rw [off r _ hz,z.fderiv_eq]
    simp [van]
  have eb : EqOn ((fun z => r.val z * q z) ∘ F.chart.symm)
      (fun x => φ x * q (F.chart.symm x)) F.chart.target := fun x hx =>
    congrArg (fun t => t * q (F.chart.symm x)) (er hx)
  have au := ae_restrict_of_forall_mem (μ:=windowHaar) F.chart.open_target.measurableSet (fun x hx => ea hx)
  have bu := ae_restrict_of_forall_mem (μ:=windowHaar) F.chart.open_target.measurableSet (fun x hx => eb hx)
  refine ⟨Integrable.congr it au,Integrable.congr iv bu,?_⟩
  refine (integral_congr_ae au).symm.trans (Eq.trans ?_ (integral_congr_ae bu))
  exact mul_left_cancel₀ (area_nonzero F.index) (et.symm.trans ((weak r).2.trans ev))

end Ricci5.Kummer.Forms.IndependentMarking
