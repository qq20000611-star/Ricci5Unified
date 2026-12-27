import Ricci5.KummerOrbitExceptionalWeakPair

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

variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {p : Labels} {σ : Tip → Bool} {g : GaugeMetric}
  {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

def seedField (M : IndependentMarking) (b : Tip) := M.atFrame (M.exceptionalSeed b)

theorem ModeSite.seed_read (s : ModeSite) (act : s.active M) (b : Tip) :
    EqOn (s.read M (M.seedField b)) (zoomTest (M.exceptionalSeed b) s.i s.o s.r s.t) modeBall :=
  fun _ hx => zoomField_test (act hx) (M.exceptional_regular b)

theorem GlobalModeData.seed_local (d : M.GlobalModeData A u g X P Q) (b : Tip) :
    M.LocalModeField (M.seedField b) := by
  intro y
  obtain ⟨s,Γ,F,hy,k,_⟩ := d.atlas y
  refine ⟨s,hy,k.active,zoomTest (M.exceptionalSeed b) s.i s.o s.r s.t,?_,?_⟩
  · exact fun x _ => (M.exceptional_zoom_closed b _ _ _ _ x).1.continuousAt.continuousWithinAt
  · exact ae_restrict_of_forall_mem measurableSet_ball fun _ hx => s.seed_read k.active b hx

theorem GlobalModeData.full_local (d : M.GlobalModeData A u g X P Q) (b : Tip) :
    M.LocalModeField (M.representativeField b (X b)) := by
  intro y
  obtain ⟨s,Γ,F,hy,k,_⟩ := d.atlas y
  exact ⟨s,hy,k.active,_,k.lift b⟩

theorem GlobalModeData.seed_continuous (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (b c : Tip) :
    Continuous (M.modePairing (M.seedField b) (M.seedField c)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨s,Γ,F,hy,k,_⟩ := d.atlas y
  let W (j) := zoomTest (M.exceptionalSeed j) s.i s.o s.r s.t
  have ct (j) : ContinuousAt (fun z => W j (s.coord z)) y :=
    (M.exceptional_zoom_closed j _ _ _ _ _).1.continuousAt.comp (s.coord_continuous hy)
  have t : ContinuousAt (fun z => formPfCross (W b (s.coord z)) (W c (s.coord z)) /
      (2 * Complex.normSq s.i.areaCoefficient)) y :=
    (cross_continuous.continuousAt.comp ((ct b).prodMk_nhds (ct c))).div_const _
  apply t.congr_of_eventuallyEq
  filter_upwards [s.open_region.mem_nhds hy] with z hz
  rw [ModeSite.pairing k.active sol _ _ hz,s.seed_read k.active b hz.2,s.seed_read k.active c hz.2]

def representsPair (M : IndependentMarking) (U V : Resolved → Two) (r : ℝ) : Prop :=
  Integrable (M.modePairing U V) flatMeasure ∧ (∫ y, M.modePairing U V y ∂flatMeasure) = r

def seedIntersection (M : IndependentMarking) (b c : Tip) :=
  ∫ y, M.modePairing (M.seedField b) (M.seedField c) y ∂flatMeasure

theorem GlobalModeData.intersection (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (b c : Tip) : M.representsPair (M.representativeField b (X b))
      (M.representativeField c (X c)) (M.seedIntersection b c) := by
  have i := (d.seed_continuous sol b c).integrable_of_hasCompactSupport
    (μ:=flatMeasure) (HasCompactSupport.of_compactSpace _)
  have j := (d.weak b).vanish sol h det (d.seed_local c) (fun _ hv => M.seed_stokes c hv)
  have l := (d.weak c).vanish sol h det (d.full_local b) (d.weak b).closed
  have eq : M.modePairing (M.representativeField b (X b)) (M.representativeField c (X c)) =
      M.modePairing (M.seedField b) (M.seedField c) + M.modePairing (M.seedField c) (X b) +
      M.modePairing (M.representativeField b (X b)) (X c) := by
    funext y
    let R := M.atlas.frame y
    let S := M.seedField b y
    let T := M.seedField c y
    change framePair R (S + X b y) (T + X c y) =
      framePair R S T + framePair R T (X b y) + framePair R (S + X b y) (X c y)
    rw [framePair_swap R _ (T + _),framePair_add,framePair_swap R (X c y),
      framePair_swap R T (S + _),framePair_add,framePair_swap R (X b y) T]
  unfold representsPair
  rw [eq]
  exact ⟨(i.add j.1).add l.1,by
    rw [integral_add' (i.add j.1) l.1,integral_add' i j.1,j.2,l.2,add_zero,add_zero];rfl⟩

end Ricci5.Kummer.Forms.IndependentMarking
