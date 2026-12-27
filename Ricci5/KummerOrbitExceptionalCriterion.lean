import Ricci5.KummerOrbitExceptionalMoment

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

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}

theorem exceptional_regular_add (M : IndependentMarking) (b : Tip)
    {w : RealCovector} (hw : SmoothCovector w) :
    M.RegularTest (M.exceptionalSeed b + exactTest w) where
  smooth F := ((M.exceptional_regular b).smooth F).add ((M.exact_regular hw).smooth F)
  natural F G hf hg x y := by
    simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply]
    exact congrArg₂ (· + ·) ((M.exceptional_regular b).natural F G hf hg x y)
      ((M.exact_regular hw).natural F G hf hg x y)

theorem exceptional_zoom_closed (M : IndependentMarking) (b : Tip) (i : ChartIndex)
    (o : C2) (r t : ℝ) (x : C2) :
    Mode.ClosedTwoAt (zoomTest (M.exceptionalSeed b) i o r t) x := by
  obtain ⟨sm,cl⟩ := M.exceptional_closed b i
  refine ⟨((liftTwo r t).contDiff.comp (sm.comp (zoom_smooth o r t))).contDiffAt.of_le (by simp),?_⟩
  have e := extDeriv_pullback (sm.differentiable (by simp) (zoom o r t x))
    (zoom_smooth o r t).contDiffAt (by simp)
  simp_rw [zoom_deriv] at e
  change extDeriv ((r*t)⁻¹ • (fun z => (M.exceptionalSeed b i (zoom o r t z)).compContinuousLinearMap
    (stretchMap r t))) x = 0
  rw [extDeriv_smul,e,cl]
  simp;right;ext z;rfl

theorem corrected_zoom_closed (M : IndependentMarking) (b : Tip) {w : RealCovector}
    (hw : SmoothCovector w) {i : ChartIndex} {o x : C2} {r t : ℝ}
    (hx : zoom o r t x ∈ i.domain) :
    Mode.ClosedTwoAt (zoomTest (M.exceptionalSeed b + exactTest w) i o r t) x := by
  have eq : zoomTest (M.exceptionalSeed b + exactTest w) i o r t =
      zoomTest (M.exceptionalSeed b) i o r t + scaledExact i o r t w := by
    funext z
    simp only [zoomTest,Pi.add_apply,map_add,scaledExact]
  rw [eq]
  obtain ⟨sm,cl⟩ := scaledExact_regular hw hx
  exact (M.exceptional_zoom_closed b i o r t x).add ⟨sm.of_le (by simp),cl⟩

theorem PointwiseSolution.exceptional_modes (sol : M.PointwiseSolution A a K q D H u)
    (ori : M.OrientedMetric A u) {G : Mat} (hn : A * G * Aᵀ = 1)
    {w : Tip → RealCovector} (hw : ∀ b, SmoothCovector (w b))
    (fixed : ∀ b, M.pairedDerivative (w b) =
      M.representativeData A u b (M.seedMoment A u b) (w b)) :
    (∀ b c s, Integrable (restrictionDensity (M.exceptionalSeed b + exactTest (w b)) c s) ∧
      (∫ z, restrictionDensity (M.exceptionalSeed b + exactTest (w b)) c s z) =
        if c = b then 1 else 0) ∧
    ∀ y, ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ) (Γ : C2 → QuatCalc.Connection),
      i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧ closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
      ∀ x ∈ ball (0:C2) (1/2), let B := fun z j => M.localTriple A u i o r t j z
                               Mode.RicciFlatAt B Γ x ∧ ∀ b, Mode.KernelAt B Γ
                                 (Mode.projected B (zoomTest (M.exceptionalSeed b + exactTest (w b))
                                   i o r t)) x := by
  refine ⟨fun b c s => M.exceptional_corrected_period b c s (hw b),?_⟩
  intro y
  obtain ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,info⟩ := sol.ricci_flat ori y
  refine ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,fun x hx => ⟨info x hx,?_⟩⟩
  apply (info x hx).modes (fun b => zoomTest (M.exceptionalSeed b + exactTest (w b)) i o r t)
    (M.seedMoment A u)
  intro b
  filter_upwards [isOpen_ball.eventually_mem hx] with z hz
  have dz := dom (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)
    (ball_subset_closedBall hz))
  refine ⟨M.corrected_zoom_closed b (hw b) (i.chart_target ▸ dz.1),?_⟩
  exact (sol.rows_zoom (M.exceptional_regular_add b (hw b)) i o hr ht dz).trans
    ((M.representative_iff hn u b _ _).mp (fixed b) _)

end Ricci5.Kummer.Forms.IndependentMarking
