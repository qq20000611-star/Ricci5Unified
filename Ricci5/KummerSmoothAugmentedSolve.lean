import Ricci5.KummerChartSmoothGlue
import Ricci5.KummerPrescribedAllOrders
import Ricci5.KummerAugmentedUniqueness

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! On a fixed marked fibre the augmented problem has a unique smooth
solution for arbitrary smooth data. No uniform estimate in the parameter
is asserted here. -/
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


theorem WeakAugmented.replace_ae {M : IndependentMarking} {g : GaugeMetric}
    {a b : RealCovector} {f : Resolved → ℝ} {u : Resolved → Period} {c : ℝ} {v : Period}
    (h : M.WeakAugmented g a f u c v) (e : ∀ᵐ y ∂flatMeasure, b y = a y) :
    M.WeakAugmented g b f u c v := by
  constructor
  · intro r
    have eq : fluxTest M.atlas r.val (M.dualFlux g a) =ᵐ[flatMeasure]
        fluxTest M.atlas r.val (M.dualFlux g b) := by
      filter_upwards [e] with y hy
      simp only [fluxTest,dualFlux,cutFlux,raisedCovector,hy]
    exact ⟨(h.1 r).1.congr eq,(integral_congr_ae eq).symm.trans (h.1 r).2⟩
  · intro φ hs
    have eq : M.dualDensity φ a =ᵐ[flatMeasure] M.dualDensity φ b := by
      filter_upwards [e] with y hy
      simp only [dualDensity,covChart_congr_point (M.atlas.frame y) hy]
    exact ⟨(h.2 φ hs).1.congr eq,by rw [←integral_congr_ae eq]; exact (h.2 φ hs).2⟩

def SmoothAugmented (M : IndependentMarking) (g : GaugeMetric)
    (f : Resolved → ℝ) (u : Resolved → Period) (t : RealCovector × ℝ × Period) : Prop :=
  SmoothCovector t.1 ∧ (∀ y, M.weightedCodifferential g t.1 y + t.2.1 = f y) ∧
    M.pairedDerivative t.1 + M.basisTerm t.2.2 = u

theorem smooth_augmented_unique (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) {g : GaugeMetric}
    {f : Resolved → ℝ} {u : Resolved → Period} {t z : RealCovector × ℝ × Period}
    (ht : M.SmoothAugmented g f u t) (hz : M.SmoothAugmented g f u z) : t = z := by
  obtain ⟨a,c,v⟩ := M.augmented_unique h hp g ht.1 hz.1
    ((M.scalarEquation_iff h g ht.1 f t.2.1).mpr ht.2.1) ht.2.2
    ((M.scalarEquation_iff h g hz.1 f z.2.1).mpr hz.2.1) hz.2.2
  exact Prod.ext a (Prod.ext c v)

theorem smooth_augmented_solve (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {u : Resolved → Period} (hu : SmoothRows u) :
    ∃ a : RealCovector, M.SmoothAugmented g f u (a,M.scalarCoeff f,harmonicCoeff p u) ∧
      ∀ t, M.SmoothAugmented g f u t → t = (a,M.scalarCoeff f,harmonicCoeff p u) := by
  obtain ⟨b,wb,cs⟩ := M.weak_augmented_charts h hp g gap hf hu
  obtain ⟨a,sa,ea,_⟩ := (M.chart_system_all_orders h g hf hu cs).global_representative
  obtain ⟨sc,de⟩ := (M.weak_augmented_classical h g sa hf hu _ _).mp (wb.replace_ae ea)
  have sol : M.SmoothAugmented g f u (a,M.scalarCoeff f,harmonicCoeff p u) :=
    ⟨sa,(M.scalarEquation_iff h g sa _ _).mp sc,de⟩
  exact ⟨a,sol,fun _ ht => M.smooth_augmented_unique h hp ht sol⟩

theorem smooth_augmented_bijective (M : IndependentMarking) {p : Tip → Period}
    {s : Tip → Bool} (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {u : Resolved → Period} (hu : SmoothRows u) :
    ∃! t, M.SmoothAugmented g f u t := by
  obtain ⟨a,sol,uniq⟩ := M.smooth_augmented_solve h hp g gap hf hu
  exact ⟨_,sol,uniq⟩

theorem smooth_coulomb_iff (M : IndependentMarking) {p : Tip → Period}
    {s : Tip → Bool} (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {u : Resolved → Period} (hu : SmoothRows u) :
    (∃! a : RealCovector, SmoothCovector a ∧ M.weightedCodifferential g a = 0 ∧
      M.pairedDerivative a = u) ↔ moment u = 0 := by
  constructor
  · rintro ⟨a,⟨sa,_,eq⟩,_⟩
    exact ((M.weak_classical_iff sa hu).mpr eq).zero_moment
  intro hz
  obtain ⟨a,sol,uniq⟩ := M.smooth_augmented_solve h hp g gap
    (f:=0) contMDiff_const hu
  have sc : M.scalarCoeff 0 = 0 := by simp [scalarCoeff]
  have hc : harmonicCoeff p u = 0 := by simp [harmonicCoeff,hz]
  have bv : M.basisTerm 0 = 0 := by funext y; simp [basisTerm]
  rw [sc,hc] at sol uniq
  obtain ⟨sa,eq,de⟩ := sol
  refine ⟨a,⟨sa,funext fun y => ?_,?_⟩,?_⟩
  · simpa using eq y
  · simpa only [bv,add_zero] using de
  · rintro b ⟨sb,gc,db⟩
    have hb : M.SmoothAugmented g 0 u (b,0,0) := by
      refine ⟨sb,?_,?_⟩
      · intro y
        simp [gc]
      · simp [db,bv]
    exact congrArg Prod.fst (uniq _ hb)

end Ricci5.Kummer.Forms.IndependentMarking
