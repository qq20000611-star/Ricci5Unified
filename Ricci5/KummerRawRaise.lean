import Ricci5.KummerAreaRaiseBound
import Ricci5.KummerAreaCoeffJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Index raising on each actual patch, differentiated in the relative
length. A single compact cylinder controls both spatial derivatives
and their Hölder modulus for every parameter derivative. -/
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

local instance rawOp1 : NormedAddCommGroup Op := inferInstance
local instance rawOp2 : NormedSpace ℝ Op := inferInstance
local instance rawGrad1 : NormedAddCommGroup Grad := inferInstance
local instance rawGrad2 : NormedSpace ℝ Grad := inferInstance
local instance rawHess1 : NormedAddCommGroup Hess := inferInstance
local instance rawHess2 : NormedSpace ℝ Hess := inferInstance
local instance rawJet1 : NormedAddCommGroup FullJet := inferInstance
local instance rawJet2 : NormedSpace ℝ FullJet := inferInstance
local instance rawJet3 : NormedAddCommGroup (FullJet →L[ℝ] FullJet) := inferInstance
local instance rawJet4 : NormedSpace ℝ (FullJet →L[ℝ] FullJet) := inferInstance

def rawRaise (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (y : Resolved) (x : E) (b : ℝ) : Op :=
  act (areaPath P p b y x)⁻¹

private def rawActN (n : ℕ) (z : (ℝ × AreaLabel) × E) : Op :=
  iteratedDeriv n (fun c => areaAct ((c,z.1.2),z.2)) z.1.1

private def rawActJet (n : ℕ) (z : (ℝ × AreaLabel) × E) : FullJet →L[ℝ] FullJet :=
  let A := fun x => rawActN n (z.1,x)
  applyJet (A z.2) (df A z.2) (df (df A) z.2)

private theorem rawAct_jet_smooth (n : ℕ) {z : (ℝ × AreaLabel) × E}
    (sm : ContDiffAt ℝ ∞ areaAct z) : ContDiffAt ℝ 1 (rawActJet n) z := by
  have d : ContDiffAt ℝ ∞ (rawActN n) z := cylinder_param_smooth sm n
  exact (applyJet_smooth d (spatial_smooth d)
    (spatial_smooth (spatial_smooth d))).of_le (by simp)

theorem raw_raise_bound {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ)
    (le : δ ≤ 1/4) :
    ∃ (r : ℝ) (M : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < M n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}, SmallScale P r →
      (∀ y, (p y).valid P y δ) → ∀ u ∈ ball (1:ℝ) (1/2), ∀ y,
      (∀ x ∈ ball (p y).center δ, ContDiffAt ℝ ∞ (rawRaise P p y x) u) ∧
      ∀ n, ∀ {w : E → E} {s B : ℝ}, 0 < s → s < δ → OnBall w (p y).center s α B →
        OnBall (fun x => (iteratedDeriv n (rawRaise P p y x) u) (w x))
          (p y).center s α (M n * B) := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  have h := box hd le
  have sm (z) (hz : z ∈ chartCylinder (areaLabels ε δ) areaCenter 1 (1/2) δ) :
      ContDiffAt ℝ ∞ areaAct z := areaAct_smooth h hz
  choose M pos bound _ osc using fun n => cylinder_bound h.compact h.centers
    (fun z hz => rawAct_jet_smooth n (sm z hz))
  refine ⟨min ε capScaleThreshold,fun n => 4*M n,lt_min he capScaleThreshold_pos,
    fun n => mul_pos (by norm_num) (pos n),?_⟩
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
      rawRaise P p y x =ᶠ[𝓝 u] fun t => areaAct ((t,q),x) := by
    filter_upwards [isOpen_ball.mem_nhds hit] with t ht
    have e : areaProfile (t,q) x = areaPath P p t y x :=
      areaPath_eq cs valid le (ball_subset_closedBall ht) y hx
    exact congrArg (fun m : Square => act m⁻¹) e.symm
  constructor
  · intro x hx
    have hx' : x ∈ closedBall (areaCenter q) δ := hc.symm ▸ ball_subset_closedBall hx
    have d : ContDiffAt ℝ ∞ (fun t : ℝ => ((t,q),x)) u :=
      (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const
    have tsm : ContDiffAt ℝ ∞ (fun t => areaAct ((t,q),x)) u :=
      (sm ((u,q),x) ⟨hu,hq,hx'⟩).comp u (f:=fun t => ((t,q),x)) d
    exact tsm.congr_of_eventuallyEq (eq x hx)
  intro n w s B hs sub hw
  have incl : closedBall (p y).center s ⊆ closedBall (areaCenter q) δ := by
    rw [hc]
    exact closedBall_subset_closedBall sub.le
  let A := fun x => rawActN n ((u,q),x)
  let L := fun x => rawActJet n ((u,q),x)
  have ds (x) (hx : x ∈ closedBall (p y).center s) : ContDiffAt ℝ 2 A x := by
    have d : ContDiffAt ℝ ∞ (rawActN n) ((u,q),x) :=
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
