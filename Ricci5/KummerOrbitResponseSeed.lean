import Ricci5.KummerOrbitResponseMajorant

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
local instance instResponseSeedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem natural_response_seed {m D k θ : ℝ} (hm : 0 < m) (hd : 1 ≤ D) (hk : 0 < k)
    (hp : 0 < θ) (C K L B F : ℝ) (lp : 0 ≤ L) (bp : 0 ≤ B) (fp : 0 ≤ F) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {M : Labels → IndependentMarking}
      {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {P : BackgroundScale}
      {d R : ℝ} {p u : Labels} {s : Tip → Bool}, 0 < d → R ∈ Ioc (0:ℝ) 1 →
      u ∈ ball (0:Labels) (d/2) → (∀ w, (M w).atlas = P) →
      ∀ {H τ J Z V W X Y Q : ℝ}, (M u).NaturalSolution P s p u R K L H τ J Z V W X Y Q (T u) →
      (∀ i, magnitude (p i+u i) ≤ C) →
      (∀ i, ((M u).tip i).scale.a ∈ Icc (m*R^8) (D*R^8)) →
      (M u).ShiftRegion k (D*R^8) R →
      |K*gain (R^8)| ≤ 1/8 → criticalRate D * (K*gain (R^8))^2 ≤ 1/4 →
      let A := fun w => normalizer (R^8) (p+w)
      VariationData M A T P (closedBall 0 d) → ∀ v : Labels,
      ResponseLaw M A T d (parameterField (solutionField T) v) (responseRhs M A T v) →
      (∀ b : ScaleChart m D, b.M = M u → b.a = R^8 → ‖b.site.backgroundRate M A v u 0‖ ≤ B) →
      ∀ f : Resolved → ℝ, (∀ y, ‖gramRate M A v u y‖^2 ≤ f y) → Integrable f flatMeasure →
      (∫ y, rowWeight D k R y * f y ∂flatMeasure) ≤ F*(errorSize (R^8))^2 →
      ∀ b : ScaleChart m D, b.M = M u → b.A = A u → b.a = R^8 → b.small → b.width θ →
      ∀ r ∈ Ioo (0:ℝ) (1/2),
      (∫ x in closedBall (0:C2) r, ‖parameterField (solutionField T) v u b.site x‖^2 ∂windowHaar)
        ≤ N*b.weight^2 := by
  obtain ⟨G,gp,ctrl⟩ := response_pointwise hm D
  obtain ⟨U,up,mass⟩ := natural_correction_mass C K L lp hk hd
  obtain ⟨S,sp,seed⟩ := scale_field_seed hm D hp
  let I := 32 * rowOperatorBound^2 * G * B^2
  have ip : 0 ≤ I := by unfold I; positivity
  refine ⟨S*(2*F+I*U),by positivity,?_⟩
  intro M T P d R p u s dp hr hu atlas H τ J Z V W X Y Q info band strip reg sm tiny A data v law bg f maj fi fm b em ea er small wide r rr
  obtain ⟨ei,wi,wb⟩ := mass R hr p u s (M u) P (T u) info band reg
  obtain ⟨_,h,det,hn,_,_,_,_,_,pt,_,spat,_⟩ := info
  have sites (y) : ∃ t : ScaleChart m D, t.M = M u ∧ t.y = y ∧
      ‖t.site.backgroundRate M A v u 0‖ ≤ B := by
    obtain ⟨i,inst,o,l,t,eq,rp,tp,dom,geom,_⟩ := spat y
    let z : ScaleChart m D := ⟨M u,_,s,A u,h,det,hn,R^8,pow_pos hr.1 8,strip,y,i,inst,o,l,t,
      eq,rp,tp,dom,by
        cases i with
        | cap => exact geom
        | window => exact ⟨geom.1,geom.2.2⟩⟩
    exact ⟨z,rfl,rfl,bg z rfl rfl⟩
  let g := fun y => 2*f y + I*(M u).variationDensity (correctionOrbit T u) y
  have gi : Integrable g flatMeasure := (fi.const_mul 2).add (ei.const_mul I)
  have bd (y) : ‖responseLoad M A T v u y‖^2 ≤ g y :=
    (ctrl data atlas dp hu v B bp sites y).trans (add_le_add
      (mul_le_mul_of_nonneg_left (maj y) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  obtain ⟨c⟩ := data.inner_cover
  have src := data.response_cover dp hu v c law bd
  have act := b.common em atlas (closedBall 0 d)
  have ct : ContinuousOn (parameterField (solutionField T) v u b.site) modeBall :=
    ((law.jets b.site act).sm u hu).continuousOn
  have wc := rowWeight_cont D k hr.1
  obtain ⟨_,bc⟩ := isCompact_univ.exists_bound_of_continuousOn wc.continuousOn
  have wf : Integrable (fun y => rowWeight D k R y * f y) flatMeasure :=
    fi.bdd_mul wc.aestronglyMeasurable (ae_of_all _ fun y => bc y (mem_univ y))
  have gm := row_mass_add wf wi fm wb ip
  have uh : u ∈ closedBall (0:Labels) d :=
    ball_subset_closedBall (ball_subset_ball (by linarith : d/2 ≤ d) hu)
  change b.A = normalizer (R^8) (p+u) at ea
  rw [←em,←ea] at pt
  rw [←em] at reg
  exact seed b small wide data c act r rr uh em ea _ (law.approx u hu) ct er pt hr.1 hk hd
    reg sm tiny g gi src (2*F+I*U) (by rw [er]; exact gm)

end Ricci5.Kummer.Forms.IndependentMarking
