import Ricci5.KummerOrbitGluingChart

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
local instance instGluingFrameTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open scoped Matrix.Norms.Operator

theorem matrixAct_mul (A B : Mat) (X : ChartTriple) :
    matrixAct (A * B) X = matrixAct A (matrixAct B X) := by
  funext j
  change tripleMap X ((A*B) j) = tripleMap (fun k => tripleMap X (B k)) (A j)
  simp only [tripleMap,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_apply,Fin.sum_univ_three]
  module

def recoverTriple (p : Mat × ChartTriple) :=
  matrixAct (PeriodChart.root p.1) p.2

theorem recoverTriple_reg {p : Mat × ChartTriple} (h : ContDiffAt ℝ ∞ PeriodChart.root p.1) :
    ContDiffAt ℝ ∞ recoverTriple p := by
  have m : ContDiff ℝ ∞ matrixActionMap :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Mat) (F:=ChartTriple →L[ℝ] ChartTriple) matrixActionMap
  exact (m.contDiffAt.comp p (h.comp p contDiffAt_fst)).clm_apply contDiffAt_snd

theorem recoverTriple_zero (X : ChartTriple) : recoverTriple (0,X) = X := by
  simp [recoverTriple,PeriodChart.root_zero,matrixAct_one]

variable {c C ε : ℝ} {a : ModeConstants c C}

theorem GluingChart.base_eq (i : GluingChart a ε) (u : Labels) :
    i.base u = matrixAct (i.s u).A ∘ i.raw u := by
  funext x j
  rw [base,approximateTriple,axis,←(i.s u).M.plane_value]
  simp only [markedPlane,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
  rfl

theorem GluingChart.recover (i : GluingChart a ε) {u : Labels} (hu : u ∈ a.ball)
    (h : IsUnit (PeriodChart.root (i.arg u))) (x : C2) :
    recoverTriple (i.arg u,i.base u x) = i.raw u x := by
  have e : PeriodChart.root (i.arg u) * (i.s u).A = 1 := by
    rw [(i.shift_data hu).2.2]
    exact Matrix.mul_nonsing_inv _ ((PeriodChart.root _).isUnit_iff_isUnit_det.mp h)
  rw [recoverTriple,i.base_eq,Function.comp_apply,←matrixAct_mul,e,matrixAct_one]
  rfl

theorem GluingChart.raw_difference (a : ModeConstants c C) (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧
      FamilyJets a.ball GluingChart.wt (fun i : GluingChart a ε => i.raw - i.frame) := by
  let _ := two_finite
  obtain ⟨ε,ep,K,cp,z,reg,mem⟩ := gluing_root_range a hC
  let I := GluingChart a ε
  let U := fun i : I => fun u x => (i.arg u,i.base u x)
  let V := fun i : I => fun u x => ((0:Mat),i.frame u x)
  have arg := GluingChart.arg_jets a ε hC
  have base := GluingChart.base_jets a ε
  have frame := GluingChart.frame_jets a ε
  have wt (i : I) : 0 ≤ i.wt := i.wt_pos.le
  have arg' := arg.grow wt (η:=fun _ => 1) fun i => i.z.weight_le_one i.small
  have uj : FamilyJets a.ball (fun _ => 1) U := arg'.pair base isOpen_ball fun _ => zero_le_one
  have vj : FamilyJets a.ball (fun _ => 1) V :=
    (family_zero (E:=Mat) _).pair frame isOpen_ball fun _ => zero_le_one
  have d : FamilyJets a.ball GluingChart.wt (fun i : I => U i - V i) := by
    have neg := (GluingChart.correction_jets a ε).smul isOpen_ball (fun _ => -1)
    simp only [abs_neg,abs_one,mul_one] at neg
    apply (arg.pair neg isOpen_ball wt).congr isOpen_ball
    intro i u _ x _
    simp [U,V]
  obtain ⟨D,bd⟩ := base.bounded
  obtain ⟨G,bg⟩ := frame.bounded
  have compact := cp.prod (isCompact_closedBall (0:ChartTriple) (max D G))
  have gap := uj.gap vj d isOpen_ball GluingChart.wt_pos compact
    (φ:=recoverTriple) (fun _ h => recoverTriple_reg (reg _ h.1).1) (by
      intro i u hu x hx
      exact ⟨⟨mem i u hu,closedBall_subset_closedBall (le_max_left _ _) (bd i u hu x hx)⟩,
        ⟨z,closedBall_subset_closedBall (le_max_right _ _) (bg i u hu x hx)⟩⟩)
  refine ⟨ε,ep,gap.congr isOpen_ball ?_⟩
  intro i u hu x _
  simp only [Pi.sub_apply,Function.comp_apply,U,V,recoverTriple_zero,i.recover hu (reg _ (mem i u hu)).2]


theorem GluingChart.mark_smooth (i : GluingChart a ε) {u} (hu : u ∈ a.ball) (b : Tip) :
    FrameSmoothAt (fun t => (i.s t).M.tip b) u := by
  obtain ⟨σ,M,T,nat,h⟩ := i.family.marked
  obtain ⟨_,_,obs⟩ := uniform_observed_frames ‖i.p‖ a.e.dp
  have dp := a.e.dp
  have rp := (i.s u).pos
  have m := (lt_min_iff.mp (mem_ball_zero_iff.mp (h u hu).1)).1
  have real (w) (hw : w ∈ ball (0:Labels) a.e.d) :
      (M w).Realizes (relativePeriod (i.R^8) i.p w) σ := by
    obtain ⟨_,_,_,_,_,_,_,_,sol⟩ := nat.sol w hw
    exact sol.2.1
  have r := (obs i.R rp i.p le_rfl σ M real (i.shift u)
    (mem_ball_zero_iff.mpr (by unfold shift;linarith))).1
  apply frame_from_observed (M:=fun v => (i.s v).M) rp _ b
  apply (r.comp u (i.shift_data hu).2.1.1).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hu] with v hv
  exact congrArg (observedFrame i.R) (h v hv).2.2.2.1

theorem GluingChart.raw_regular (i : GluingChart a ε) {u} (hu : u ∈ a.ball) (x : C2) :
    ContDiffAt ℝ ∞ (uncurry i.raw) (u,x) := by
  apply scaled_joint (M:=fun z : Labels × C2 => (i.s z.1).M) (x:=Prod.snd) _ contDiffAt_snd
  intro b
  exact FrameSmoothAt.comp (m:=fun t => (i.s t).M.tip b) (f:=Prod.fst) (i.mark_smooth hu b) contDiffAt_fst

theorem GluingChart.frame_regular (i : GluingChart a ε) {u} (hu : u ∈ a.ball)
    {x} (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (uncurry i.frame) (u,x) := i.ctrl.joint u hu x hx

theorem GluingChart.frame_region (i : GluingChart a ε) {u} (hu : u ∈ a.ball)
    {x} (hx : x ∈ ball (0:C2) (1/4)) : i.frame u x ∈ unitRegion (a.H 0 0) := by
  let t := i.z.site
  exact gram_region t.i ((i.s u).sol.local_gram t.i t.o t.hr t.ht
    (i.ctrl.active u hu (modeDisk_sub (ball_subset_closedBall hx)))) (i.ctrl.jets.value hu hx)

def GluingChart.extend {η : ℝ} (i : GluingChart a ε) (le : ε ≤ η) : GluingChart a η :=
  ⟨i.P,i.R,i.p,i.s,i.z,i.central,i.family,i.small,i.upper.trans_le le,i.za,i.atlas,i.width,i.active⟩

theorem GluingChart.raw_jets (h : FamilyJets a.ball GluingChart.wt
    (fun i : GluingChart a ε => i.raw - i.frame)) :
    FamilyJets a.ball (fun _ => 1) (GluingChart.raw (a:=a) (ε:=ε)) := by
  have d := h.grow (fun i => i.wt_pos.le) (η:=fun _ => 1) (fun i => i.z.weight_le_one i.small)
  apply (d.add (GluingChart.frame_jets a ε) isOpen_ball).congr isOpen_ball
  intro i u _ x _
  simp

end Ricci5.Kummer.Forms.IndependentMarking
