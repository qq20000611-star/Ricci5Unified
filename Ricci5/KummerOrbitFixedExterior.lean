import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitOuterExclusion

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


open Hopf
def capZone : Set Resolved := ⋃ b : Tip, {y | radius b (blowdown y) < 3*gateRadius/4 ∧
    denominator b (blowdown y) < (3*coreRadius/4)^2}

theorem capZone_open : IsOpen capZone :=
  isOpen_iUnion fun b => (isOpen_lt ((continuous_radius b).comp continuous_blowdown)
    continuous_const).inter (isOpen_lt ((continuous_denominator b).comp continuous_blowdown)
      continuous_const)

theorem capZone_coords {y : Resolved} (hy : y ∈ capZone) :
    ∃ (b : Tip) (side : Bool) (p : affineDomain), chartParam b side p = y ∧
      radiusSq p.val < (3*coreRadius/4)^2 := by
  obtain ⟨b,hb⟩ := mem_iUnion.mp hy
  have den : denominator b (blowdown y) < (3*coreRadius/4)^2 := hb.2
  obtain ⟨side,hs⟩ : ∃ side, y ∈ chartSet b side := by
    rcases charts_cover_core b y (hb.1.trans (by core_bound))
      (den.trans (by core_bound)) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let p := affineChart b side ⟨y,hs⟩
  have eq : chartParam b side p = y :=
    congrArg Subtype.val ((affineChart b side).left_inv ⟨y,hs⟩)
  refine ⟨b,side,p,eq,?_⟩
  rw [←(cap_radius_data b side p).2,eq]
  exact den

def fixedS : ℝ := (coreRadius/2)^2/2

theorem far_active {y : Resolved} (hy : y ∉ capZone) : y ∈ exterior fixedS := by
  intro b hb
  exact hy (mem_iUnion.mpr ⟨b,hb.1.trans_lt (by core_bound),
    hb.2.trans_lt (by unfold fixedS; core_bound)⟩)

theorem fixed_active (M : IndependentMarking) : exterior fixedS ⊆ exterior M.atlas.S := by
  intro y hy b hb
  exact hy b ⟨hb.1,hb.2.trans (by unfold fixedS;linarith only [M.atlas.fit])⟩

theorem far_window {y : Resolved} (hy : y ∉ capZone) :
    ∃ (w : Torus) (_ : Nonempty (ChartIndex.window w).domain),
      y ∈ (ChartIndex.window w).chart.source := by
  have hr := exterior_regular (by unfold fixedS; core_bound) (far_active hy)
  obtain ⟨t,ht⟩ := Quotient.exists_rep (blowdown y)
  have hrep : quotientPoint t=blowdown y := ht
  have hreg : quotientPoint t∈regular := hrep.symm ▸ hr
  let i := ChartIndex.window t
  let p : i.domain := ⟨(0,0),window_origin hreg⟩
  let _ : Nonempty i.domain := ⟨p⟩
  have h0 : baseWindow t (0,0) = blowdown y := by
    have e : wrap (pair 0 0)=0 := by
      rw [show pair 0 0 = 0 by ext j; fin_cases j <;> rfl, wrap_origin_eq]
    change quotientPoint (t+wrap (pair 0 0))=_
    rw [e,add_zero,hrep]
  have z : i.param p = y := by
    change lift Hopf.north (baseWindow t (0,0))=y
    rw [h0,lift_regular_inverse _ hr]
  exact ⟨t,⟨p⟩,z ▸ i.param_mem_source p⟩

theorem fixed_margin :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∉ capZone,
      ∃ (w : Torus) (_ : Nonempty (ChartIndex.window w).domain) (o : C2),
        let i := ChartIndex.window w
        i.chart.symm o = y ∧ ball o d ⊆ i.chart.target ∩ i.chart.symm ⁻¹' exterior fixedS := by
  classical
  let K := capZoneᶜ
  have hk : IsCompact K := capZone_open.isClosed_compl.isCompact
  choose w inst src using (fun x : K => far_window x.property)
  let e := fun x : K => @ChartIndex.chart _ (.window (w x)) (inst x)
  have get (x : K) : ∃ r : ℝ, 0 < r ∧ ball (e x x) r ⊆
      (e x).target ∩ (e x).symm ⁻¹' exterior fixedS := by
    have h := src x
    exact Metric.isOpen_iff.mp ((e x).isOpen_inter_preimage_symm (exterior_open _))
      _ ⟨(e x).map_source h,show (e x).symm (e x x) ∈ exterior fixedS by
        rw [(e x).left_inv h];exact far_active x.property⟩
  choose r rp inc using get
  let U := fun x : K => (e x).source ∩ (e x) ⁻¹' ball (e x x) (r x/2)
  have op (x) : IsOpen (U x) := (e x).isOpen_inter_preimage isOpen_ball
  have cov : K ⊆ ⋃ x, U x := fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,src _,mem_ball_self (half_pos (rp _))⟩
  obtain ⟨s,sub⟩ := hk.elim_finite_subcover U op cov
  have sm : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x ∈ s, d < r x/2 :=
    (eventually_all_finset s).mpr fun x _ => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (rp x)))
  have pos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,bd⟩ := (pos.and sm).exists
  refine ⟨d,hd,?_⟩
  intro y hy
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (sub hy)
  refine ⟨w x,inst x,e x y,(e x).left_inv h.1,?_⟩
  intro z hz
  apply inc x
  have m : dist (e x y) (e x x) < r x/2 := h.2
  have l : dist z (e x y) < d := hz
  exact (dist_triangle z (e x y) (e x x)).trans_lt (by linarith only [m,l,bd x hx])

end Ricci5.Kummer.Forms.IndependentMarking
