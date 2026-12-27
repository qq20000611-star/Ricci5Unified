import Ricci5.KummerChartWedgeIntegral
import Ricci5.KummerNonlinearIteration

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Global Stokes cancellation for polarized potentials and the exact
normalizing constant of every nonlinear iterate on Kummer K3. -/
noncomputable section
open Bundle Manifold MeasureTheory Set Function Filter Topology
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm Forms DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace Resolved := borel Resolved
private local instance : BorelSpace Resolved := ⟨rfl⟩

private theorem mixed_finset_sum (P : BackgroundScale) {ι : Type*} (s : Finset ι)
    (f : ι → KummerFunction) (g : KummerFunction) (y : Resolved) :
    mixedDensity P (fun x => ∑ i ∈ s, f i x) g y=∑ i ∈ s, mixedDensity P (f i) g y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mixed_zero_off_support P contMDiff_const g.contMDiff (by simp)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have smooth : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) (fun x => ∑ j ∈ s, f j x) :=
      ContMDiff.sum (fun j _ => (f j).contMDiff)
    rw [mixed_add_left P (f i).contMDiff smooth g.contMDiff,ih]

theorem integral_mixed_density (P : BackgroundScale) (f g : KummerFunction) :
    (∫ x, mixedDensity P f g x ∂metricMeasure P)=0 := by
  classical
  choose α F distinguished active using active_distinguished_frame P
  let U (x : Resolved) := (F x).chart.source∩(F x).index.active P.S
  have opn (x : Resolved) : IsOpen (U x) := (F x).chart.open_source.inter ((F x).index.active_open _)
  have cover : (Set.univ : Set Resolved)⊆⋃ x, U x :=
    fun x _ => mem_iUnion.mpr ⟨x,(F x).in_source,active x⟩
  obtain ⟨s,sub⟩ := isCompact_univ.elim_finite_subcover U opn cover
  have cov : (Set.univ : Set Resolved)⊆⋃ i : s, U i := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (sub hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨ρ,subord⟩ := SmoothPartitionOfUnity.exists_isSubordinate realModel isClosed_univ
    (fun i : s => U i) (fun i => opn i) cov
  let part (i : s) : KummerFunction := ⟨fun x => ρ i x*f x,(ρ i).contMDiff.mul f.contMDiff⟩
  have split : (f : Resolved → ℝ)=(fun x => ∑ i : s, part i x) := by
    funext x
    change f x=∑ i : s, ρ i x*f x
    rw [←Finset.sum_mul]
    have one := ρ.sum_eq_one (mem_univ x)
    simpa [finsum_eq_sum_of_fintype] using (congrArg (fun v : ℝ => v*f x) one).symm
  have vanish (i : s) : (∫ x, mixedDensity P (part i) g x ∂metricMeasure P)=0 :=
    integral_mixed_of_chart_support P (F i) (distinguished i) (part i).contMDiff g.contMDiff
      (tsupport_mul_subset_left.trans (subord i))
  have point (x : Resolved) : mixedDensity P f g x=∑ i : s, mixedDensity P (part i) g x := by
    conv_lhs => rw [split]
    exact mixed_finset_sum P Finset.univ part g x
  letI : IsFiniteMeasure (metricMeasure P) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  simp_rw [point]
  rw [integral_finsetSum _ (fun i _ => (mixedDensity_smooth P (part i).contMDiff g.contMDiff).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp [vanish]

theorem integral_quadratic_density (P : BackgroundScale) (f : KummerFunction) :
    (∫ x, mongeDensity P f 0 x ∂metricMeasure P)=0 := by
  have h := integral_mixed_density P f f
  simp_rw [mixed_self P f.contMDiff,integral_const_mul] at h
  linarith

theorem iteration_multiplier_eq_mass (P : BackgroundScale) (f : KummerFunction) :
    multiplier P (nonlinearDatum P f)=massConstant P (metricMeasure P) := by
  letI : IsFiniteMeasure (metricMeasure P) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I:=realModel) (M:=Resolved) (smoothMetric P)
  unfold multiplier massConstant
  change (∫ x,1+mongeDensity P f 0 x ∂metricMeasure P)/_ = _
  rw [integral_add (integrable_const _) ((mongeDensity_smooth P f.contMDiff 0).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),integral_quadratic_density,add_zero]

theorem next_preserves_mass (P : BackgroundScale) (f : KummerFunction) (x : Resolved) :
    mongeLinear P (nextPotential P f) x=massConstant P (metricMeasure P)*(P.relativeDensity x)⁻¹-
      (1+mongeDensity P f 0 x) := by
  rw [←iteration_multiplier_eq_mass P f]
  exact (next_equation P f).2 x

end Ricci5.Kummer.RealGeometry
