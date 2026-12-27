import Ricci5.KummerOrbitEHInterior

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
local instance instEHTensorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C ε : ℝ} {a : ModeConstants c C}

def EHChart.formGap (i : EHChart a ε) (u : Labels) :=
  i.amount • (i.error u ∘ modeContraction)

def EHChart.tensorGap (i : EHChart a ε) (u : Labels) :=
  coreTensorGap (i.g.raw u) (i.g.frame u) (i.alpha u) (i.omega u) i.amount ∘ modeContraction

def EHChart.first (i : EHChart a ε) (u : Labels) (x : C2) :=
  (i.g.raw u (modeContraction x), i.amount • i.alpha u (modeContraction x))

def EHChart.second (i : EHChart a ε) (u : Labels) (x : C2) :=
  (i.g.frame u (modeContraction x), i.amount • i.omega u (modeContraction x))

theorem EHChart.amount_pos (i : EHChart a ε) : 0 < i.amount := i.g.square_pos

theorem EHChart.tensorGap_eq (i : EHChart a ε) (u : Labels) :
    i.tensorGap u = tensorSlots ∘ i.first u - tensorSlots ∘ i.second u := by
  funext x
  simp only [tensorGap,coreTensorGap,first,second,Function.comp_apply,Pi.sub_apply,
    tensorSlots_smul,smul_sub]

theorem GluingEstimate.form_gap (e : GluingEstimate a ε) (hc : 0 < c) :
    FamilyJets a.ball EHChart.amount (EHChart.formGap (a:=a) (ε:=ε)) :=
  (e.error_jets hc).scale isOpen_ball (t:=EHChart.amount) (fun i => (abs_of_pos i.amount_pos).le)

theorem GluingEstimate.pair_gap (e : GluingEstimate a ε) (hc : 0 < c) :
    FamilyJets a.ball EHChart.amount (fun i : EHChart a ε => i.first - i.second) := by
  have d := (e.triple.grow (η:=GluingChart.square) (fun i => i.wt_pos.le)
    (fun i => i.wt_le)).contract isOpen_ball
  apply ((d.reindex EHChart.g).pair (e.form_gap hc) isOpen_ball
    (fun i => i.amount_pos.le)).congr isOpen_ball
  intro i u _ x _
  simp only [EHChart.first,EHChart.second,EHChart.formGap,EHChart.error,
    Function.comp_apply,Pi.smul_apply,Pi.sub_apply,smul_sub]
  rfl

theorem EHChart.second_bound (a : ModeConstants c C) (ε : ℝ) :
    FamilyJets a.ball (fun _ => 1) (EHChart.second (a:=a) (ε:=ε)) :=
  (((GluingChart.frame_jets a ε).contract isOpen_ball).reindex EHChart.g).pair
    (EHChart.scaled_omega a ε) isOpen_ball (fun _ => zero_le_one)

theorem GluingEstimate.first_bound (e : GluingEstimate a ε) (hc : 0 < c) :
    FamilyJets a.ball (fun _ => 1) (EHChart.first (a:=a) (ε:=ε)) := by
  have g := (e.pair_gap hc).grow (η:=fun _ => 1) (fun i => i.amount_pos.le)
    (fun i => pow_le_one₀ i.g.z.ha.le i.g.le_one)
  apply (g.add (EHChart.second_bound a ε) isOpen_ball).congr isOpen_ball
  intro i u _ x _
  simp

theorem GluingEstimate.tensor_gap (e : GluingEstimate a ε) (hc : 0 < c) :
    FamilyJets a.ball EHChart.amount (EHChart.tensorGap (a:=a) (ε:=ε)) := by
  let _ := two_finite
  obtain ⟨G,raw⟩ := EHChart.raw_region a ε hc
  have f := e.first_bound hc
  have t := EHChart.second_bound a ε
  obtain ⟨A,fa⟩ := f.bounded
  obtain ⟨B,tb⟩ := t.bounded
  have grow {S T : ℝ} (le : S ≤ T) {Y : ChartTriple} (h : Y ∈ unitRegion S) : Y ∈ unitRegion T :=
    ⟨⟨⟨closedBall_subset_closedBall le h.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩
  have cp := (unitRegion_compact (max G (a.Q 0))).prod (isCompact_closedBall (0:Two) (max A B))
  have bd := f.gap t (e.pair_gap hc) isOpen_ball EHChart.amount_pos cp
    (φ:=tensorSlots) (fun _ hw => tensorSlots_smooth (unitRegion_unit hw.1)) (by
      intro i u hu x hx
      have m := modeContraction_self (modeDisk_sub (ball_subset_closedBall hx))
      refine ⟨⟨grow (le_max_left _ _) (raw i u hu _ m),mem_closedBall_zero_iff.mpr ?_⟩,
        ⟨grow (le_max_right _ _) (i.frame_full_region hu m),mem_closedBall_zero_iff.mpr ?_⟩⟩
      · exact (norm_snd_le _).trans ((mem_closedBall_zero_iff.mp (fa i u hu x hx)).trans (le_max_left _ _))
      · exact (norm_snd_le _).trans ((mem_closedBall_zero_iff.mp (tb i u hu x hx)).trans (le_max_right _ _)))
  exact bd.congr isOpen_ball fun i u _ x _ => congrFun (i.tensorGap_eq u) x


theorem EHChart.tensor_regular (i : EHChart a ε) (hc : 0 < c) {u} (hu : u ∈ a.ball)
    {x} (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (uncurry i.tensorGap) (u,x) := by
  obtain ⟨_,raw⟩ := EHChart.raw_region a ε hc
  have m := modeContraction_self hx
  have j := (i.g.raw_regular hu _).prodMk (i.g.comparison_regular i.cap hu m)
  have k := (tensorSlots_smooth (w:=(i.g.raw u (modeContraction x),i.alpha u (modeContraction x)))
    (unitRegion_unit (raw i u hu _ m))).comp
      (f:=fun z : Labels × C2 => (i.g.raw z.1 z.2,i.alpha z.1 z.2)) (u,modeContraction x) j
  have h := k.comp (f:=fun z : Labels × C2 => (z.1,modeContraction z.2)) (u,x)
    (contDiffAt_fst.prodMk (modeContraction_smooth.contDiffAt.comp _ contDiffAt_snd))
  exact (h.sub ((i.g.mode i.b).tensor_regular u hu x hx)).const_smul i.amount

/-- All relative derivatives are taken on one marking. The weight here is
the square of the physical small scale, with no loss in the derivative orders. -/
theorem GluingEstimate.core_mixed (e : GluingEstimate a ε) (hc : 0 < c)
    (n k : ℕ) {r : ℝ} (hr : r ≤ 1/4) :
    MixedInteriorBounds (fun _ : EHChart a ε => a.ball)
      EHChart.amount EHChart.formGap n k r ∧
    MixedInteriorBounds (fun _ : EHChart a ε => a.ball)
      EHChart.amount EHChart.tensorGap n k r :=
  ⟨(e.form_gap hc).mixed isOpen_ball (convex_ball _ _) EHChart.amount_pos
    (fun i _ hu _ hx => (i.error_regular hu hx).const_smul i.amount) n k hr,
   (e.tensor_gap hc).mixed isOpen_ball (convex_ball _ _) EHChart.amount_pos
    (fun i _ hu _ hx => i.tensor_regular hc hu hx) n k hr⟩

end Ricci5.Kummer.Forms.IndependentMarking
