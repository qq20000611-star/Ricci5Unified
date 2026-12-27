import Ricci5.KummerOrbitModeChange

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
local instance instModeSliceTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-- A parameter value of the family, with all forms read on the prescribed atlas. -/
structure ModeSlice (P : BackgroundScale) (R : ℝ) where
  M : IndependentMarking
  atlas : M.atlas = P
  p : Labels
  σ : Tip → Bool
  A : Mat
  seq : OrbitSeq
  K : ℝ
  q : ℝ
  D : ℝ
  H : ℝ
  X : Tip → Resolved → Two
  F : Tip → GlobalModeForm
  Q : Tip → GlobalModeForm
  pos : 0 < R
  realises : M.Realizes p σ
  det : M.densityClose
  normed : A * intersection p * Aᵀ = 1
  small : |K * gain (R^8)| ≤ 1/8
  shell : ∀ b, (M.tip b).scale.S < modeShell
  sol : M.PointwiseSolution A (R^8) K q D H seq
  data : M.GlobalModeData A seq (RealGeometry.smoothMetric P) X F Q

variable {P : BackgroundScale} {R : ℝ} (s t : ModeSlice P R) (b c : Tip)

def ModeSlice.error (b : Tip) := s.M.comparisonError b (s.X b)

theorem ModeSlice.same_atlas : s.M.atlas = t.M.atlas := s.atlas.trans t.atlas.symm

theorem ModeSlice.comparison_local : s.M.LocalModeField (s.M.comparisonField b) := by
  intro y
  obtain ⟨w,Γ,L,hy,k,_⟩ := s.data.atlas y
  refine ⟨w,hy,k.active,_,w.read_regular (comparison_probe (s.shell b)).1,?_⟩
  exact ae_restrict_of_forall_mem measurableSet_ball fun _ hx => w.comparison_read s.M b hx

theorem ModeSlice.comparison_closed (v : RealCovector) (hv : SmoothCovector v) :
    s.M.weakOrthogonal (s.M.comparisonField b) (exactTest v) := by
  change s.M.vanishingPair (s.M.comparisonField b) (s.M.atFrame (exactTest v))
  unfold vanishingPair
  rw [comparison_regular_pair (s.M.exact_regular hv)]
  exact (comparison_probe (s.shell b)).stokes v hv

theorem ModeSlice.pair_rep {Y : Resolved → Two} {r : ℝ}
    (loc : s.M.LocalModeField Y) (cl : ∀ v, SmoothCovector v → s.M.weakOrthogonal Y (exactTest v))
    (seed : t.M.representsPair Y (t.M.seedField c) r) :
    t.M.representsPair Y (t.M.representativeField c (t.X c)) r := by
  have h : t.M.representsPair Y (t.X c) 0 :=
    (t.data.weak c).vanish t.sol t.realises t.det (loc.change_atlas (s.same_atlas t))
      (fun v hv => (cl v hv).change_atlas (s.same_atlas t))
  simpa only [add_zero] using! (seed.symm.add_left h.symm).symm

theorem ModeSlice.mixed_rep :
    t.M.representsPair (s.M.representativeField b (s.X b)) (t.M.representativeField c (t.X c))
      (if c = b then -1/2 else 0) := by
  apply s.pair_rep t c (s.data.full_local b) (s.data.weak b).closed
  apply representsPair.change_atlas (s.same_atlas t)
  apply representsPair.symm
  apply t.pair_rep s b (t.data.seed_local c) (fun _ hv => t.M.seed_stokes c hv)
  exact ((seed_mixed (s.same_atlas t) b c).change_atlas (t.same_atlas s)).symm

theorem ModeSlice.mixed_comparison :
    t.M.representsPair (s.M.comparisonField b) (t.M.representativeField c (t.X c))
      (if c = b then -1/2 else 0) :=
  s.pair_rep t c (s.comparison_local b) (s.comparison_closed b)
    (comparison_seed_mixed (s.same_atlas t) (s.shell b) c)

/-- The intersection pairing annihilates the errors even when both parameters
and exceptional spheres vary. -/
theorem ModeSlice.mixed_null : s.M.vanishingPair (s.error b) (t.error c) := by
  have f := comparison_mixed (s.same_atlas t) (s.shell b) (t.shell c)
  have g := t.mixed_comparison s c b
  simp only [eq_comm (a:=b) (b:=c)] at g
  have h := ((s.mixed_comparison t b c).sub_left (s.mixed_rep t b c)).change_atlas (t.same_atlas s)
  simpa only [sub_self] using! ((f.sub_left g.symm).symm.sub_left h.symm).symm

end Ricci5.Kummer.Forms.IndependentMarking
