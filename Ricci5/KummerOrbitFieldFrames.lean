import Ricci5.KummerOrbitFieldScaling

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
local instance instFieldFramesTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {y : Resolved} {s : ModeSite}

theorem ModeSite.read_frame (s : ModeSite) (X : Resolved → Two) (hy : y ∈ s.region)
    (F : SurfaceFrame y) :
    s.read M X (s.coord y) =
      liftTwo s.r s.t ((M.framePull F (X y)).compContinuousLinearMap
        (fderiv ℝ (F.chart ∘ s.i.chart.symm) (s.i.chart y))) := by
  ext z
  rw [show z = ![z 0,z 1] by funext j;fin_cases j <;> rfl,
    s.read_apply M X hy,stretch_form s.hr s.ht]
  let T := fderiv ℝ (F.chart ∘ s.i.chart.symm) (s.i.chart y)
  have e (v : C2) : T (normalizedStretch s.r s.t v) = realFrame F (s.basis hy v) := by
    rw [realFrame_transition (s.frame hy) F,
      show realFrame (s.frame hy) (s.basis hy v) = s.stretch v from
        (realFrame _).apply_symm_apply _]
    rfl
  let a := normalizedStretch s.r s.t
  change _ = M.framePull F (X y) (T ∘ ![a (z 0),a (z 1)])
  rw [show T ∘ ![a (z 0),a (z 1)] = ![T (a (z 0)),T (a (z 1))] by
    funext i;fin_cases i <;> rfl,framePull_apply]
  unfold a
  rw [e,e,←realFrame_transition,←realFrame_transition]

theorem ModeSite.read_regular (s : ModeSite) {B : WedgeTest} (h : M.RegularTest B) :
    ContinuousOn (s.read M (M.atFrame B)) modeBall := by
  intro x hx
  let y := s.point x
  let F := M.atlas.frame y
  let i := F.index
  let : Nonempty i.domain := ⟨F.parameter⟩
  have hy : y ∈ s.region := s.mem_region hx
  let T := fun z => fderiv ℝ (i.chart ∘ s.i.chart.symm) (s.i.chart z)
  let V := fun z => liftTwo s.r s.t ((B i (i.chart z)).compContinuousLinearMap (T z))
  have ht : ContinuousAt T y := by
    have a : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (F.chart ∘ s.i.chart.symm) (s.i.chart y) :=
      (chart_change_hol (s.frame hy) F).restrict_scalars ℝ
    exact (a.fderiv_right (m:=1) (by simp)).continuousAt.comp (s.i.chart.continuousAt hy.1)
  have m : ContinuousAt (fun z =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (T z) : Two →L[ℝ] Two)) y :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.continuousAt.comp ht
  have c : ContinuousAt (B i) (F.chart y) := by rw [F.value];exact (h.smooth F).continuousAt
  have vc : ContinuousAt V y := (liftTwo s.r s.t).continuous.continuousAt.comp
    (m.clm_apply (c.comp (i.chart.continuousAt F.in_source)))
  have co : ContinuousAt (fun z => s.read M (M.atFrame B) (s.coord z)) y := by
    apply vc.congr_of_eventuallyEq
    filter_upwards [s.open_region.mem_nhds hy,i.chart.open_source.mem_nhds F.in_source,
      (i.active_open M.atlas.S).mem_nhds (M.atlas.frame_active y)] with z hz hz' ha
    obtain ⟨p,rfl⟩ := i.source_rep hz'
    rw [s.read_frame _ hz (i.atParam p),framePull_test (i.atParam p) ha h]
    unfold V
    rw [i.chart_param]
    rfl
  have t : ContinuousWithinAt (fun z => s.read M (M.atFrame B) (s.coord (s.point z))) modeBall x :=
    co.comp_continuousWithinAt (f:=s.point) (x:=x) (s.point_continuous x hx)
  exact t.congr (fun z hz => by rw [s.coord_point hz]) (by rw [s.coord_point hx])

theorem ModeSite.comparison_read (s : ModeSite) (M : IndependentMarking) (b : Tip) :
    EqOn (s.read M (M.comparisonField b))
      (s.read M.collarAtlas (M.collarAtlas.atFrame (M.comparisonTest b))) modeBall := by
  intro x hx
  have eq (y : Resolved) (hy : y ∈ s.region) :
      s.read M (M.comparisonField b) (s.coord y) =
      s.read M.collarAtlas (M.collarAtlas.atFrame (M.comparisonTest b)) (s.coord y) := by
    ext z
    rw [show z = ![z 0,z 1] by funext j;fin_cases j <;> rfl,
      s.read_apply _ _ hy,s.read_apply _ _ hy,comparisonField,framePull_apply,
      ←realFrame_transition,←realFrame_transition]
  simpa only [s.coord_point hx] using eq (s.point x) (s.mem_region hx)


variable {X : Resolved → Two} {V : GlobalModeForm} {F : C2 → Two}

theorem GlobalRepresentative.read_at (h : GlobalRepresentative M X V) (s : ModeSite)
    (rep : SiteRepresentative s M X F) (hy : y ∈ s.region) :
    s.read M (M.inAtlas V) (s.coord y) = F (s.coord y) := by
  ext z
  rw [show z = ![z 0,z 1] by funext i;fin_cases i <;> rfl,s.read_apply _ _ hy,inAtlas,h.2 s F rep y hy]
  let L := realFrame (M.atlas.frame y)
  let A := s.basis hy
  change F (s.coord y) (A.symm ∘ (L.symm ∘ ![L (A (z 0)),L (A (z 1))])) = _
  congr 1
  funext i
  fin_cases i <;> simp

theorem GlobalRepresentative.read_continuous (h : GlobalRepresentative M X V)
    (loc : M.LocalModeField X) (s : ModeSite) : ContinuousOn (s.read M (M.inAtlas V)) modeBall := by
  intro x hx
  let y := s.point x
  have hy : y ∈ s.region := s.mem_region hx
  obtain ⟨t,ht,_,G,k⟩ := loc y
  have co : ContinuousAt (fun z => s.read M (M.inAtlas V) (s.coord z)) y := by
    have c : ContinuousAt (fun z => G (t.coord z)) y :=
      (k.1.continuousAt (isOpen_ball.mem_nhds ht.2)).comp (t.coord_continuous ht)
    have m : ContinuousAt (fun z => (ContinuousAlternatingMap.compContinuousLinearMapCLM
        (s.matrix t z) : Two →L[ℝ] Two)) y :=
      ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.continuousAt.comp
        (s.matrix_continuous t hy ht)
    apply (m.clm_apply c).congr_of_eventuallyEq
    filter_upwards [s.open_region.mem_nhds hy,t.open_region.mem_nhds ht] with z a b
    rw [←h.read_at t k b]
    ext v
    rw [show v = ![v 0,v 1] by funext i;fin_cases i <;> rfl,s.read_change _ _ _ a b]
    change _ = t.read M (M.inAtlas V) (t.coord z) (s.matrix t z ∘ ![v 0,v 1])
    congr 1
    funext i
    fin_cases i <;> rfl
  have z : ContinuousWithinAt (fun z => s.read M (M.inAtlas V) (s.coord (s.point z))) modeBall x :=
    co.comp_continuousWithinAt (f:=s.point) (x:=x) (s.point_continuous x hx)
  exact z.congr (fun u hu => by rw [s.coord_point hu]) (by rw [s.coord_point hx])

theorem GlobalRepresentative.read_site (h : GlobalRepresentative M X V)
    (loc : M.LocalModeField X) (s : ModeSite) :
    SiteRepresentative s M X (s.read M (M.inAtlas V)) := by
  refine ⟨h.read_continuous loc s,?_⟩
  rw [Filter.EventuallyEq,ae_restrict_iff' (show MeasurableSet modeBall from measurableSet_ball)]
  filter_upwards [zoom_ae h.in_frame s.i s.o s.hr s.ht] with x hx
  intro a
  unfold ModeSite.read zoomField
  rw [hx (s.target a)]

end Ricci5.Kummer.Forms.IndependentMarking
