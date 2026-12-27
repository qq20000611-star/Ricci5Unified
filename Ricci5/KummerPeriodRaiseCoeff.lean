import Ricci5.KummerAreaRaiseBound
import Ricci5.KummerAreaCoeffJets
import Ricci5.KummerAreaParameter
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! All period derivatives of the index-raising coefficient preserve
the spatial second-order Hölder estimate. The parameter interval and
the small-scale threshold are independent of the derivative order. -/
noncomputable section
open Filter Topology Metric Matrix
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open private areaAct areaAct_smooth applyJet applyJet_eq applyJet_smooth onBall_jet_action
  from Ricci5.KummerAreaRaiseBound
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000

local notation "Op" => (E →L[ℝ] E)
local notation "Grad" => (E →L[ℝ] Op)
local notation "Hess" => (E →L[ℝ] Grad)
local notation "df" => fderiv ℝ
local notation "∞" => (⊤ : ℕ∞)

local instance periodOp1 : NormedAddCommGroup Op := inferInstance
local instance periodOp2 : NormedSpace ℝ Op := inferInstance
local instance periodGrad1 : NormedAddCommGroup Grad := inferInstance
local instance periodGrad2 : NormedSpace ℝ Grad := inferInstance
local instance periodHess1 : NormedAddCommGroup Hess := inferInstance
local instance periodHess2 : NormedSpace ℝ Hess := inferInstance
local instance periodJet1 : NormedAddCommGroup FullJet := inferInstance
local instance periodJet2 : NormedSpace ℝ FullJet := inferInstance
local instance periodJet3 : NormedAddCommGroup (FullJet →L[ℝ] FullJet) := inferInstance
local instance periodJet4 : NormedSpace ℝ (FullJet →L[ℝ] FullJet) := inferInstance

def periodRaise (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (y : Resolved) (x : E) (u : ℝ) : Op :=
  act (areaPath P p (areaCoordinate u) y x)⁻¹

private def periodAct (z : (ℝ × AreaLabel) × E) : Op :=
  areaAct ((areaCoordinate z.1.1,z.1.2),z.2)

private def periodActN (n : ℕ) (z : (ℝ × AreaLabel) × E) : Op :=
  iteratedDeriv n (fun c => periodAct ((c,z.1.2),z.2)) z.1.1

private def periodActJet (n : ℕ) (z : (ℝ × AreaLabel) × E) : FullJet →L[ℝ] FullJet :=
  let A := fun x => periodActN n (z.1,x)
  applyJet (A z.2) (df A z.2) (df (df A) z.2)

private theorem periodAct_jet_smooth (n : ℕ) {z : (ℝ × AreaLabel) × E}
    (sm : ContDiffAt ℝ ∞ periodAct z) : ContDiffAt ℝ 1 (periodActJet n) z := by
  have d : ContDiffAt ℝ ∞ (periodActN n) z := cylinder_param_smooth sm n
  exact (applyJet_smooth d (spatial_smooth d)
    (spatial_smooth (spatial_smooth d))).of_le (by simp)

theorem period_raise_bound {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ)
    (le : δ ≤ 1/4) :
    ∃ (r ρ : ℝ) (M : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < M n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}, SmallScale P r →
      (∀ y, (p y).valid P y δ) → ∀ u ∈ ball (0:ℝ) ρ, ∀ y,
      (∀ x ∈ ball (p y).center δ, ContDiffAt ℝ ∞ (periodRaise P p y x) u) ∧
      ∀ n, ∀ {w : E → E} {s B : ℝ}, 0 < s → s < δ → OnBall w (p y).center s α B →
        OnBall (fun x => (iteratedDeriv n (periodRaise P p y x) u) (w x))
          (p y).center s α (M n * B) := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  have h := box hd le
  obtain ⟨ρ,_,hr,_,map,coordSm,_⟩ := area_parameter (η:=1/2) (by norm_num)
  have inc : closedBall (0:ℝ) (ρ/2) ⊆ ball 0 ρ := closedBall_subset_ball (half_lt_self hr)
  have sm (z) (hz : z ∈ chartCylinder (areaLabels ε δ) areaCenter 0 (ρ/2) δ) :
      ContDiffAt ℝ ∞ periodAct z := by
    have hc := coordSm.contDiffAt (isOpen_ball.mem_nhds (inc hz.1))
    have d : ContDiffAt ℝ ∞ (fun w : (ℝ × AreaLabel) × E =>
        ((areaCoordinate w.1.1,w.1.2),w.2)) z :=
      ((hc.comp z (contDiffAt_fst.comp z contDiffAt_fst)).prodMk
        (contDiffAt_snd.comp z contDiffAt_fst)).prodMk contDiffAt_snd
    exact (areaAct_smooth h (z:=((areaCoordinate z.1.1,z.1.2),z.2))
      ⟨ball_subset_closedBall (map (inc hz.1)),hz.2⟩).comp z d
  choose M pos bound _ osc using fun n => cylinder_bound h.compact h.centers
    (fun z hz => periodAct_jet_smooth n (sm z hz))
  refine ⟨min ε capScaleThreshold,ρ/2,fun n => 4*M n,lt_min he capScaleThreshold_pos,
    half_pos hr,fun n => mul_pos (by norm_num) (pos n),?_⟩
  intro P p small valid u hit y
  have ps : SmallScale P ε := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  have cs : SmallScale P capScaleThreshold := ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  let q := areaLabel P (p y)
  have hq : q ∈ areaLabels ε δ := areaLabel_mem ps (valid y)
  have hc : areaCenter q = (p y).center := areaLabel_center _ _
  have hu := ball_subset_closedBall hit
  have eq (x : E) (hx : x ∈ ball (p y).center δ) :
      periodRaise P p y x =ᶠ[𝓝 u] fun t => periodAct ((t,q),x) := by
    filter_upwards [isOpen_ball.mem_nhds (inc hu)] with t ht
    have e : areaProfile (areaCoordinate t,q) x = areaPath P p (areaCoordinate t) y x :=
      areaPath_eq cs valid le (ball_subset_closedBall (map ht)) y hx
    exact congrArg (fun m : Square => act m⁻¹) e.symm
  constructor
  · intro x hx
    have hx' : x ∈ closedBall (areaCenter q) δ := hc.symm ▸ ball_subset_closedBall hx
    have d : ContDiffAt ℝ ∞ (fun t : ℝ => ((t,q),x)) u :=
      (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
    have tsm : ContDiffAt ℝ ∞ (fun t => periodAct ((t,q),x)) u :=
      (sm ((u,q),x) ⟨hu,hq,hx'⟩).comp u (f:=fun t => ((t,q),x)) d
    exact tsm.congr_of_eventuallyEq (eq x hx)
  intro n w s B hs sub hw
  have incl : closedBall (p y).center s ⊆ closedBall (areaCenter q) δ := by
    rw [hc]
    exact closedBall_subset_closedBall sub.le
  let A := fun x => periodActN n ((u,q),x)
  let L := fun x => periodActJet n ((u,q),x)
  have ds (x) (hx : x ∈ closedBall (p y).center s) : ContDiffAt ℝ 2 A x := by
    have d : ContDiffAt ℝ ∞ (periodActN n) ((u,q),x) :=
      cylinder_param_smooth (sm ((u,q),x) ⟨hu,hq,incl hx⟩) n
    exact (d.comp x (f:=fun z => ((u,q),z))
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have reg (x) (hx : x ∈ closedBall (p y).center s) :
      ContDiffAt ℝ 2 (fun z => A z (w z)) x := (ds x hx).clm_apply (hw.reg x hx)
  have bj (x) (hx : x ∈ closedBall (p y).center s) :
      ‖L x‖ ≤ M n ∧ ∀ z ∈ closedBall (p y).center s, ‖L x - L z‖ ≤ M n * dist x z :=
    ⟨bound n ((u,q),x) ⟨hu,hq,incl hx⟩,fun z hz => osc n q hq u hu x (incl hx) z (incl hz)⟩
  have est := onBall_jet_action (L:=L) ha hb hs (sub.le.trans le) (pos n) hw reg
    (fun x hx => applyJet_eq (ds x hx) (hw.reg x hx)) bj
  apply est.of_germs
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball sub hx)] with z hz
  exact congrArg (fun m : Op => m (w z)) ((eq z hz).iteratedDeriv n).self_of_nhds

end Ricci5.Kummer.RealGeometry
