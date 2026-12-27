import Ricci5.KummerRadialSources
import Ricci5.KummerSmoothPhysicalForms
import Ricci5.KummerScalarCoordinates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A single globally defined real potential on the fixed resolution. In
all sixteen caps it has the prescribed radial derivative, and on the
exterior it vanishes. Smoothness across a bolt follows from constancy on
a whole neighborhood of the exceptional curve. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric FibreWeight Radial

def radialPotential (a S B : ℝ) (F : SupportedFlux S B) (x : ℝ) :=
  ∫ t in (2*B)..x, slope a S F.val t

theorem potential_deriv {a S B : ℝ} (hS : 0<S) (F : SupportedFlux S B) (x : ℝ) :
    HasDerivAt (radialPotential a S B F) (slope a S F.val x) x := by
  have hc := (slope_smooth_of_flux (a:=a) hS F.smooth F.core).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem potential_smooth {a S B : ℝ} (hS : 0<S) (F : SupportedFlux S B) :
    ContDiff ℝ (⊤ : ℕ∞) (radialPotential a S B F) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (potential_deriv hS F x).differentiableAt,?_⟩
  rw [show deriv (radialPotential a S B F)=slope a S F.val from
    funext fun x => (potential_deriv hS F x).deriv]
  exact slope_smooth_of_flux hS F.smooth F.core

theorem potential_exterior {a S B x : ℝ} (F : SupportedFlux S B) (hx : 2*B≤x) :
    radialPotential a S B F x=0 := by
  unfold radialPotential
  rw [show (∫ t in (2*B)..x, slope a S F.val t) = ∫ _ in (2*B)..x, (0:ℝ) from
    intervalIntegral.integral_congr (fun t ht => by
      rw [uIcc_of_le hx] at ht
      simp [slope,F.exterior t ht.1])]
  simp

theorem potential_core {a S B x : ℝ} (hS : 0<S) (F : SupportedFlux S B) (hx : x≤S) :
    radialPotential a S B F x=radialPotential a S B F S := by
  have hc := (slope_smooth_of_flux (a:=a) hS F.smooth F.core).continuous
  have z : (∫ t in x..S, slope a S F.val t)=0 := by
    rw [show (∫ t in x..S, slope a S F.val t)=∫ _ in x..S, (0:ℝ) from
      intervalIntegral.integral_congr (fun t ht => by
        rw [uIcc_of_le hx] at ht
        simp [slope,F.core t ht.2])]
    simp
  simpa only [radialPotential,z,add_zero] using
    intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (hc.intervalIntegrable (2*B) x) (hc.intervalIntegrable x S)

def potential (P : BackgroundScale) (B : ℝ) (U : SupportedFlux P.S B) (y : Resolved) : ℝ := by
  classical
  exact if y∈exterior B then 0 else radialPotential P.a P.S B U (base (blowdown y))

theorem potential_in_cap (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B)
    (hfit : 2*B<(coreRadius/2)^2) (b : Tip) (s : Bool) (q : affineDomain) :
    potential P B U (chartParam b s q)=radialPotential P.a P.S B U (radiusSq q.val) := by
  classical
  unfold potential
  split_ifs with he
  · exact (potential_exterior U (exterior_cap_flat hfit b s q he).le).symm
  rw [base_near b (param_mem b s q).1.le,(cap_radius_data b s q).2]

theorem in_cap_germ (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B)
    (hfit : 2*B<(coreRadius/2)^2) {y : Resolved} (F : SurfaceFrame y) {b : Tip} {s : Bool}
    (hi : F.index=.cap b s) : inCoordinates F (potential P B U) =ᶠ[𝓝 F.parameter.val]
        radialPotential P.a P.S B U ∘ radiusSq := by
  rcases F with ⟨i,q,hy⟩
  change i=.cap b s at hi
  subst i
  letI : Nonempty (ChartIndex.cap b s).domain := ⟨q⟩
  filter_upwards [affineDomain_open.mem_nhds q.property] with z hz
  change potential P B U ((ChartIndex.cap b s).chart.symm z)=_
  rw [(ChartIndex.cap b s).chart_symm_param ⟨z,hz⟩]
  exact potential_in_cap P U hfit b s ⟨z,hz⟩

theorem potential_exterior_germ (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B) {y : Resolved} (F : SurfaceFrame y)
    (hy : y∈exterior B) : inCoordinates F (potential P B U) =ᶠ[𝓝 F.parameter.val] (fun _ => 0) := by
  have he : F.chart.symm F.parameter.val∈exterior B := by rwa [frame_inverse_parameter F]
  filter_upwards [(F.chart.symm.continuousAt (frame_parameter_mem_target F)).preimage_mem_nhds
    ((exterior_open B).mem_nhds he)] with z hz
  change F.chart.symm z∈exterior B at hz
  simp [inCoordinates,potential,hz]

private theorem smooth_in_cap (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B) (q : C2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (radialPotential P.a P.S B U ∘ radiusSq) q := by
  by_cases hb : q.2=0
  · apply (contDiffAt_const (c:=radialPotential P.a P.S B U P.S)).congr_of_eventuallyEq
    have hi : radiusSq q<P.S := by simpa [radiusSq,hb] using P.hS
    filter_upwards [radiusSq_continuous.continuousAt.eventually_lt continuousAt_const hi] with p hp
    exact potential_core P.hS U hp.le
  exact (potential_smooth P.hS U).contDiffAt.comp q (radiusSq_smoothAt hb)

theorem smooth_in_frame (P : BackgroundScale) {B : ℝ} (U : SupportedFlux P.S B)
    (hfit : 2*B<(coreRadius/2)^2) {y : Resolved} (F : SurfaceFrame y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (inCoordinates F (potential P B U)) F.parameter.val := by
  by_cases he : y∈exterior B
  · exact contDiffAt_const.congr_of_eventuallyEq (potential_exterior_germ P U F he)
  obtain ⟨i,q,hq,hactive⟩ := active_charts_cover hfit y
  let G : SurfaceFrame y := ⟨i,q,hq⟩
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (inCoordinates G (potential P B U)) G.parameter.val := by
    cases i with
    | window t => exact False.elim (he hactive)
    | cap b s =>
      exact (smooth_in_cap P U G.parameter.val).congr_of_eventuallyEq (in_cap_germ P U hfit G rfl)
  rw [←transition_value F G] at hg
  exact (hg.comp _ (((chart_change_hol F G).restrict_scalars ℝ).of_le le_top)).congr_of_eventuallyEq
    (change_coordinates F G (potential P B U))

end Ricci5.Kummer.RadialHodge
