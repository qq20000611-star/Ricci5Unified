import Ricci5.KummerCoreArithmetic
import Ricci5.KummerShiftFamily
import Ricci5.KummerPolarProduct

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The physical core patches are disjoint. A point missed by the north chart lies on the south zero-slope axis. -/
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


open Hopf Metric EHBolt

def corePatch (b : Tip) (S : ℝ) : Set Resolved :=
  {y | radius b (blowdown y) < gateRadius ∧ denominator b (blowdown y) < S}

theorem patch_meas (b : Tip) (S : ℝ) : MeasurableSet (corePatch b S) :=
  ((isOpen_lt ((continuous_radius _).comp continuous_blowdown) continuous_const).inter
    (isOpen_lt ((continuous_denominator _).comp continuous_blowdown) continuous_const)).measurableSet

theorem patch_separate {b c : Tip} {S T : ℝ} {y : Resolved}
    (h : y ∈ corePatch b S) (k : y ∈ corePatch c T) : b = c := by
  obtain ⟨t,ht⟩ := Quotient.exists_rep (blowdown y)
  have e : quotientPoint t = blowdown y := ht
  have l := h.1
  have r := k.1
  rw [←e,radius_mk] at l r
  have lt : gateRadius < (1:ℝ)/4 := by norm_num [gateRadius]
  by_contra ne
  exact Set.disjoint_left.mp (tip_balls_disjoint ne) (mem_ball.mpr (l.trans lt))
    (mem_ball.mpr (r.trans lt))

theorem cap_in_patch (b : Tip) (side : Bool) (p : affineDomain) (S : ℝ) :
    chartParam b side p ∈ corePatch b S ↔ radiusSq p.val < S := by
  exact ⟨fun h => (cap_radius_data b side p).2 ▸ h.2,fun h =>
    ⟨(param_mem b side p).1,(cap_radius_data b side p).2.trans_lt h⟩⟩

theorem patch_height (P : BackgroundScale) : P.S < coreRadius^2 := by
  have e : (coreRadius/2)^2 < coreRadius^2 := by core_bound
  exact (by linarith [P.hS] : P.S < 2*P.S).trans (P.fit.trans e)

theorem north_of_south (b : Tip) (p : affineDomain) (hp : p.val.1 ≠ 0) :
    chartParam b true p ∈ chartSet b false := by
  have h := param_mem b true p
  refine ⟨h.1,h.2.1,?_⟩
  have e := (chart_reconstruct b true _ h).2.2.1
  rw [coordinates_param] at e
  rw [← e]
  change 0 < 1 + -((1-Complex.normSq p.val.1)/(1+Complex.normSq p.val.1))
  have pos := Complex.normSq_pos.mpr hp
  have ht : (1-Complex.normSq p.val.1)/(1+Complex.normSq p.val.1) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  linarith

theorem south_exception (b : Tip) (P : BackgroundScale) {y : Resolved}
    (hy : y ∈ corePatch b P.S) (hn : y ∉ chartSet b false) :
    ∃ p : affineDomain, p.val.1 = 0 ∧ chartParam b true p = y := by
  have hs := (charts_cover_core b y hy.1 (hy.2.trans (patch_height P))).resolve_left hn
  let p := affineChart b true ⟨y,hs⟩
  have e : chartParam b true p = y :=
    congrArg Subtype.val ((affineChart b true).symm_apply_apply ⟨y,hs⟩)
  exact ⟨p,by by_contra ne; exact hn (e ▸ north_of_south b p ne),e⟩

end Ricci5.Kummer.Forms.IndependentMarking
