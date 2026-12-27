import Ricci5.KummerOrbitExceptionalStokes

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

def weakOrthogonal (M : IndependentMarking) (X : Resolved → Two) (V : WedgeTest) : Prop :=
  let f := fun y => let F := M.atlas.frame y
                    framePair F (X y) (V F.index F.parameter.val)
  Integrable f flatMeasure ∧ (∫ y, f y ∂flatMeasure) = 0

def atFrame (M : IndependentMarking) (V : WedgeTest) (y : Resolved) :=
  let F := M.atlas.frame y
  V F.index F.parameter.val

theorem weakOrthogonal.add {X Y : Resolved → Two} (hx : M.weakOrthogonal X V)
    (hy : M.weakOrthogonal Y V) : M.weakOrthogonal (X+Y) V := by
  simp only [weakOrthogonal,Pi.add_apply,framePair_add] at *
  exact ⟨hx.1.add hy.1,by rw [integral_add hx.1 hy.1,hx.2,hy.2,add_zero]⟩

theorem seed_stokes (M : IndependentMarking) (b : Tip) {w : RealCovector}
    (hw : SmoothCovector w) : M.weakOrthogonal (M.atFrame (M.exceptionalSeed b)) (exactTest w) := by
  let f (s) := (M.changeTip b s).wedgeMoment w (component 0)
  have it (s) : Integrable (f s) flatMeasure :=
    ((M.changeTip b s).paired_zero hw).1 0
  have z (s) : (∫ y, f s y ∂flatMeasure) = 0 :=
    (M.changeTip b s).integral_wedgeMoment hw rfl
  have eq : (fun y => let F := M.atlas.frame y
                      framePair F (M.atFrame (M.exceptionalSeed b) y)
                        (exactTest w F.index F.parameter.val)) =
      fun y => M.boltFactor b * (f false y - f true y) := by
    funext y
    let F := M.atlas.frame y
    let U (s) := (M.changeTip b s).markedTest (component 0) F.index F.parameter.val
    let W := exactTest w F.index F.parameter.val
    change framePair F (M.boltFactor b • (U false - U true)) W =
      M.boltFactor b * (framePair F W (U false) - framePair F W (U true))
    rw [framePair_swap]
    simp only [framePair,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sub_apply,smul_eq_mul]
    ring
  unfold weakOrthogonal
  dsimp only
  rw [eq]
  exact ⟨((it false).sub (it true)).const_mul _,by
    rw [integral_const_mul,integral_sub (it false) (it true),z,z,sub_zero,mul_zero]⟩

theorem stokes_of_energy_tail {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {w : ℕ → RealCovector}
    (hw : ∀ n, SmoothCovector (w n)) {B : ℝ}
    (bound : ∀ n, (∫ y, M.exactEnergy (w (n+1)-w n) y ∂flatMeasure) ≤ (1/64)^n * B)
    {X : Resolved → Two}
    (cv : ∀ᵐ y ∂flatMeasure, Tendsto (fun n => M.atFrame (exactTest (w n)) y) atTop (𝓝 (X y))) :
    (∀ v : RealCovector, SmoothCovector v → M.weakOrthogonal X (exactTest v)) ∧
    (∀ j, M.weakOrthogonal X (M.markedTest (component j))) := by
  let d (n) := w (n+1) - w n
  have nn (n) := M.exactEnergy_nonneg h (d n)
  have hi (n) := (M.exactEnergy_integral h (smoothCovector_sub (hw (n+1)) (hw n))).1
  constructor
  · intro v hv
    apply stokes_with_increments (f:=fun n => M.testMoment (w n) (exactTest v)) nn hi bound
      (M.exactEnergy_nonneg h v) (M.exactEnergy_integral h hv).1
      (fun n => M.testMoment_continuous (hw n) (M.exact_regular hv))
      (fun n => M.integral_exact_pair (hw n) hv)
    · intro n y
      have e : M.testMoment (w (n+1)) (exactTest v) y - M.testMoment (w n) (exactTest v) y =
          M.testMoment (d n) (exactTest v) y := by
        let F := M.atlas.frame y
        let U (z) := M.atFrame (exactTest z) y
        change framePair F (U _) (U v) - framePair F (U _) (U v) = framePair F (U (d n)) (U v)
        rw [sub_eq_iff_eq_add,←framePair_add]
        unfold U atFrame d
        rw [exactTest_sub_frame (hw _) (hw _),sub_add_cancel]
      rw [e]
      exact M.exact_pair_cauchy h _ _ _
    · filter_upwards [cv] with y hy
      exact framePair_limit (M.atlas.frame y) hy tendsto_const_nhds
  · intro j
    apply stokes_with_increments (f:=fun n => M.wedgeMoment (w n) (component j)) nn hi bound
      (fun _ => zero_le_one) (integrable_const _)
      (fun n => M.wedgeMoment_continuous (hw n) rfl)
      (fun n => M.integral_wedgeMoment (hw n) rfl)
    · intro n y
      have e := congrFun (congrFun (M.pairedDerivative_sub (hw (n+1)) (hw n)) y) j
      change (M.pairedDerivative (w (n+1)) y j - M.pairedDerivative (w n) y j)^2 ≤ _
      simp only [Pi.sub_apply] at e
      rw [←e,sq,mul_one]
      have le : M.rowEnergy (d n) y ≤ M.exactEnergy (d n) y :=
        (M.energy_window h _ y (det y) le_rfl).1.trans (le_add_of_nonneg_right (M.energy_signs h _ _).2)
      exact (Finset.single_le_sum (f:=fun i => M.pairedDerivative (d n) y i * M.pairedDerivative (d n) y i)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans le
    · filter_upwards [cv] with y hy
      exact framePair_limit (M.atlas.frame y) hy tendsto_const_nhds

end Ricci5.Kummer.Forms.IndependentMarking
