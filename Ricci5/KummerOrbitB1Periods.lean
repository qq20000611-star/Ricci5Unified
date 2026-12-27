import Ricci5.KummerOrbitB1Rates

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
local instance instB1PeriodsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C ε : ℝ} {a : ModeConstants c C}
    {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R}

def ModeSlice.exactPeriods (t : ModeSlice P R) (side : Bool) : Labels :=
  fun b j => ∫ z : ℂ, t.M.fundamentalDensity t.A t.seq j b side z

def ModeSlice.rawPeriods (t : ModeSlice P R) (side : Bool) : Labels :=
  fun b j => ∫ z : ℂ, t.M.density b side j z

theorem GluingFamily.exact_map (h : GluingFamily a ε p s) (side : Bool) :
    EqOn (fun u => (s u).exactPeriods side) (relativePeriod (R^8) p) a.ball :=
  fun u hu => funext fun b => funext fun j => ((h.period u hu).1 b side j).2

theorem GluingFamily.raw_map (h : GluingFamily a ε p s) :
    ∃ σ : Tip → Bool, ∀ u ∈ a.ball,
      let ξ := relativePeriod (R^8) p (preimageShift (R^8) p u)
      (s u).M.Realizes ξ σ ∧ ∀ side, (s u).rawPeriods side = ξ := by
  obtain ⟨σ,M,T,nat,g⟩ := h.marked
  refine ⟨σ,?_⟩
  intro u hu ξ
  obtain ⟨d,_,_,eq,_⟩ := g u hu
  have m := (lt_min_iff.mp (mem_ball_zero_iff.mp d)).1
  obtain ⟨_,_,_,_,_,_,_,_,sol⟩ := nat.sol (preimageShift (R^8) p u)
    (mem_ball_zero_iff.mpr (by linarith [a.e.dp]))
  have f : (s u).M.Realizes ξ σ := by rw [eq];exact sol.2.1
  exact ⟨f,fun side => funext fun b => funext fun j => (f b).2.2.2 side j⟩

theorem GluingFamily.period_chart (h : GluingFamily a ε p s) (side : Bool) :
    let F := fun u => (s u).exactPeriods side
    EqOn F (relativePeriod (R^8) p) a.ball ∧
    LeftInvOn (relativeOutput (R^8) p) F a.ball ∧
    RightInvOn (relativeOutput (R^8) p) F (F '' a.ball) ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) (relativeOutput (R^8) p) ∧
    ∀ u ∈ a.ball, ContDiffAt ℝ (⊤ : WithTop ℕ∞) F u ∧
      ∀ n, iteratedFDeriv ℝ n (F - relativePeriod (R^8) p) u = 0 := by
  intro F
  have e := h.exact_map side
  have l : LeftInvOn (relativeOutput (R^8) p) F a.ball := by
    intro u hu
    rw [show F u = _ from e hu,relativeOutput_period h.scale.1]
  refine ⟨e,l,?_,relativeOutput_smooth _ _,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact congrArg F (l hu)
  intro u hu
  have g := e.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu)
  refine ⟨(relativePeriod_smooth _ _).contDiffAt.congr_of_eventuallyEq g,?_⟩
  intro n
  have z : F - relativePeriod (R^8) p =ᶠ[𝓝 u] 0 := by
    filter_upwards [g] with v hv
    exact sub_eq_zero.mpr hv
  rw [(z.iteratedFDeriv ℝ n).self_of_nhds]
  simp

theorem GluingFamily.central_bound (h : GluingFamily a ε p s) (hC : 0 < C) : ‖p‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC.le).mpr fun b => (mag_sup _).1.trans (h.central b).2

theorem raw_shift_rate (a : ModeConstants c C) (ε : ℝ) (hC : 0 < C) :
    ∃ (ρ : ℝ) (K : ℕ → ℝ), 0 < ρ ∧ (∀ n, 0 < K n) ∧
    ∀ {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R},
    GluingFamily a ε p s → R^8 < ρ → ∀ side, ∀ u ∈ a.ball, ∀ n,
      ‖iteratedFDeriv ℝ n (fun v => (s v).rawPeriods side - (s v).exactPeriods side) u‖ ≤
        K n * (R^8)^6 := by
  obtain ⟨ρ,K,rp,kp,get⟩ := PeriodChart.shifts (C:=C) (show 0 < 2*a.d from mul_pos two_pos a.dp)
  refine ⟨ρ,K,rp,kp,?_⟩
  intro P R p s h hr side u hu n
  let V := preimageShift (R^8) p
  have sm := get (R^8) ⟨h.scale.1,hr⟩ p (h.central_bound hC) u
    (by rw [mul_div_cancel_left₀ _ two_ne_zero];exact hu)
  obtain ⟨_,raw⟩ := h.raw_map
  have g : (fun v => (s v).rawPeriods side - (s v).exactPeriods side) =ᶠ[𝓝 u]
      ((R^8)^2) • (V - id) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv
    rw [(raw v hv).2 side,show (s v).exactPeriods side = _ from h.exact_map side hv]
    change (R^8)^2 • (p+V v) - (R^8)^2 • (p+v) = (R^8)^2 • (V v - v)
    rw [←smul_sub,add_sub_add_left_eq_sub]
  have d : ContDiffAt ℝ n (V-id) u := (sm.2.1.of_le (by simp)).sub contDiffAt_id
  rw [(g.iteratedFDeriv ℝ n).self_of_nhds,iteratedFDeriv_const_smul_apply d,
    norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (sm.2.2.2.2.2.2 n) (sq_nonneg _)).trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
