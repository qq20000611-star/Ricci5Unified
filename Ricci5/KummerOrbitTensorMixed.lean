import Ricci5.KummerOrbitChartJetMixed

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
local instance instTensorMixedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C : ℝ} {a : ModeConstants c C}

def ModeChart.frame (i : ModeChart a) (u : Labels) :=
  i.z.site.familyFrame i.s u ∘ modeContraction

def ModeChart.tensor (i : ModeChart a) (u : Labels) :=
  i.z.site.tensorRead (i.s u).M (i.s u).A (i.s u).seq ((i.s u).Q i.b) ∘ modeContraction

theorem ModeChart.weight_pos (i : ModeChart a) : 0 < i.weight := normalWeight_pos _ _

theorem ModeChart.frame_control (i : ModeChart a) :
    ChartJetControl a.ball i.frame a.H := i.ctrl.jets.contract isOpen_ball

theorem ModeChart.frame_mem (i : ModeChart a) {u} (hu : u ∈ a.ball)
    {x} (hx : x ∈ ball (0:C2) (1/4)) : i.frame u x ∈ unitRegion (a.H 0 0) := by
  let t := i.z.site
  exact gram_region t.i ((i.s u).sol.local_gram t.i t.o t.hr t.ht
    (i.ctrl.active u hu (modeContraction_self (modeDisk_sub (ball_subset_closedBall hx)))))
    (i.frame_control.value hu hx)

theorem ModeChart.omega_regular (i : ModeChart a) (u) (hu : u ∈ a.ball)
    (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (uncurry i.omega) (u,x) := by
  have h := ((i.ctrl.reg i.b).2.1).contDiffAt
    ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show (u,modeContraction x) ∈ a.ball ×ˢ ball 0 (1/4) from
        ⟨hu,modeContraction_inside hx⟩))
  exact h.comp (f:=fun p : Labels × C2 => (p.1,modeContraction p.2)) (u,x)
    (contDiffAt_fst.prodMk (modeContraction_smooth.contDiffAt.comp _ contDiffAt_snd))

theorem ModeChart.tensor_regular (i : ModeChart a) (u) (hu : u ∈ a.ball)
    (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (uncurry i.tensor) (u,x) := by
  have h := ((i.ctrl.reg i.b).2.2).contDiffAt
    ((isOpen_ball.prod isOpen_ball).mem_nhds
      (show (u,modeContraction x) ∈ a.ball ×ˢ ball 0 (1/4) from
        ⟨hu,modeContraction_inside hx⟩))
  exact h.comp (f:=fun p : Labels × C2 => (p.1,modeContraction p.2)) (u,x)
    (contDiffAt_fst.prodMk (modeContraction_smooth.contDiffAt.comp _ contDiffAt_snd))

theorem ModeConstants.omega_control (a : ModeConstants c C) :
    ∃ H : ℕ → ℕ → ℝ, ∀ i : ModeChart a,
      ChartJetControl a.ball (fun u => i.weight⁻¹ • i.omega u) H := by
  obtain ⟨H,bd⟩ := chart_control_of_mixed (S:=a.ball) (F:=ModeChart.omega)
    (δ:=ModeChart.weight) isOpen_ball ModeChart.omega_regular
    (fun n k => a.omega_bounds n k (by constructor <;> norm_num))
  exact ⟨H,fun i => (bd i).normalize isOpen_ball i.weight_pos⟩

theorem ModeConstants.tensor_control (a : ModeConstants c C) :
    ∃ B : ℕ → ℕ → ℝ, ∀ i : ModeChart a,
      ChartJetControl a.ball (fun u => i.weight⁻¹ • i.tensor u) B := by
  let _ := two_finite
  obtain ⟨H,bd⟩ := a.omega_control
  have cp := (unitRegion_compact (a.H 0 0)).prod (isCompact_closedBall (0:Two) (H 0 0))
  obtain ⟨B,post⟩ := chart_post (φ:=tensorSlots) cp
    (fun _ hw => tensorSlots_smooth (unitRegion_unit hw.1))
    (fun k n => max (a.H k n) (H k n))
  refine ⟨B,?_⟩
  intro i
  have e : (fun u => i.weight⁻¹ • i.tensor u) = fun u =>
      tensorSlots ∘ (fun x => (i.frame u x,(i.weight⁻¹ • i.omega u) x)) := by
    funext u x
    exact (tensorSlots_smul i.weight⁻¹ (i.frame u x) (i.omega u x)).symm
  rw [e]
  exact post isOpen_ball (i.frame_control.prod (bd i) isOpen_ball)
    (fun _ hu _ hx => ⟨i.frame_mem hu hx,mem_closedBall_zero_iff.mpr ((bd i).value hu hx)⟩)

theorem ModeConstants.tensor_bounds (a : ModeConstants c C) (n k : ℕ) {r : ℝ}
    (hr : r ≤ 1/4) :
    MixedInteriorBounds (fun _ : ModeChart a => a.ball) ModeChart.weight ModeChart.tensor n k r := by
  obtain ⟨_,bd⟩ := a.tensor_control
  exact chart_mixed_of_normalized isOpen_ball (convex_ball _ _) ModeChart.weight_pos
    ModeChart.tensor_regular bd n k hr

/-- Both fields obey the same two spatial weights for all relative parameter orders.
The constants are uniform in the marked family, chart, tip and Hölder exponent. -/
theorem prescribed_tensor_mixed (hc : 0 < c) (hC : 0 < C) :
    ∃ a : ModeConstants c C, ∃ ε : ℝ, 0 < ε ∧ a.realized ε ∧
      ∀ n k, ∀ r ∈ Ioc (0:ℝ) (1/4),
        MixedInteriorBounds (fun _ : ModeChart a => a.ball) ModeChart.weight ModeChart.omega n k r ∧
        MixedInteriorBounds (fun _ : ModeChart a => a.ball) ModeChart.weight ModeChart.tensor n k r := by
  obtain ⟨a,ε,ep,h⟩ := controlled_mode_family hc hC
  exact ⟨a,ε,ep,h,fun n k _ hr =>
    ⟨a.omega_bounds n k ⟨hr.1,hr.2.trans_lt (by norm_num)⟩,a.tensor_bounds n k hr.2⟩⟩

end Ricci5.Kummer.Forms.IndependentMarking
