import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitCriticalVariation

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup

set_option synthInstance.maxHeartbeats 500000
local instance instCriticalChartTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

attribute [local instance] ScaleChart.inst
variable {d D : ℝ}

theorem ScaleChart.compact_rows (hd : 0 < d) (D : ℝ) :
    ∃ L : Set RowJetData, IsCompact L ∧ (∀ z ∈ L, negativeKernel z.1) ∧
      ∀ b : ScaleChart d D, ∀ x ∈ closedBall (0:C2) 2,
        rowJet (b.M.scaledRows b.i b.o b.r b.t) x ∈ L := by
  by_cases ne : Nonempty IndependentMarking
  case neg =>
    exact ⟨∅,isCompact_empty,fun _ h => h.elim,fun b => (ne ⟨b.M⟩).elim⟩
  obtain ⟨N⟩ := ne
  obtain ⟨G,_,frame⟩ := uniform_cap_order 8 hd D
  let L := capSymbol '' capFrameSet G
  have cp : IsCompact L := (cap_frame_compact G).image capSymbol.continuous
  obtain ⟨W,_,bd⟩ := bounded_clm_sq (E:=ChartTriple) (F:=WedgeRows) capSymbol G
  let J : Set RowJetData := {(N.localRows (.window 0) 0,0)}
  refine ⟨rowEnvelope L W ∪ J,(envelope_compact cp W).union isCompact_singleton,?_,?_⟩
  · rintro z (hz|hz)
    · obtain ⟨B,hb,e⟩ := hz.1
      rw [←e]
      exact cap_symbol_kernel hb
    obtain rfl := mem_singleton_iff.mp hz
    exact N.localRows_kernel _ _
  rintro ⟨M,p,s,A,h,det,hn,a,ha,strip,y,i,inst,o,r,t,eq,rp,tp,dom,geom⟩ x hx
  change rowJet (M.scaledRows i o r t) x ∈ _
  cases i with
  | window w =>
    obtain ⟨_,tr⟩ := geom
    subst t
    exact Or.inr (mem_singleton_iff.mpr (flat_row_jet M N w o x rp))
  | cap b side =>
    obtain ⟨_,ho,hs,rr,tt⟩ := geom
    let q : affineDomain := ⟨o,hs.trans core_three_quarters⟩
    have yz : chartParam b side q = y :=
      ((ChartIndex.cap b side).chart_symm_param q).symm.trans eq
    let j := ChartIndex.cap b side
    have e := M.cap_scaled_symbol b side o rp tp
    have reg : StrongRows (M.scaledRows j o r t) (rowEnvelope L W) W := by
      apply strong_of_bounds (M.scaledRows_smooth _ _ _ _)
      intro z hz
      have f := frame M ha (θ:=1/64) ⟨by norm_num,le_rfl⟩ strip b side q ho hs z hz
      rw [yz] at f
      have size (l : List C2) (hl : Short l) (le : l.length ≤ 8) :
          ‖jetList l (M.scaledFrame j o r t) z‖ ≤ G := by
        rw [rr,tt]
        exact f l hl le
      refine ⟨⟨_,M.cap_frame_member h det b side o rp tp (dom hz)
        (size [] (by simp [Short]) (by simp)),congrFun e.symm z⟩,?_⟩
      intro l sh _ le
      unfold j
      rw [e,jet_linear (E:=ChartTriple) (F:=WedgeRows) l capSymbol (M.scaledFrame_smooth _ _ _ _ _)]
      exact bd _ (size l sh le)
    exact Or.inl (reg.1.1 hx)

theorem ScaleChart.variation_control (hd : 0 < d) (D : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ b : ScaleChart d D, ∀ v : OrbitSeq, AllFrames v →
      ∀ x ∈ modeBall, ‖b.site.correction v x‖^2 ≤ G * b.M.variationDensity v (b.site.point x) := by
  obtain ⟨L,cp,kn,mem⟩ := compact_rows hd D
  obtain ⟨G,gp,bd⟩ := scaled_control cp kn
  refine ⟨G,gp,?_⟩
  intro b v hv x hx
  have m := (patchLimit_frame hv b.i b.o b.r b.t x (b.site.inside x hx)).1
  let y := b.site.point x
  have l := (hv (b.M.atlas.frame y)).limit
  apply le_of_tendsto_of_tendsto (m.norm.pow 2)
    ((((b.M.frameDensity_cont y).tendsto _).comp l).const_mul G)
  have h := closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)
  exact Eventually.of_forall fun n => bd b.M b.h b.det b.i b.o b.rp b.tp x (b.dom h) (mem b x h) (v n)

end Ricci5.Kummer.Forms.IndependentMarking
