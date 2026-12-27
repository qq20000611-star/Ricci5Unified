import Ricci5.KummerALEMarking

/-! # Integrability and additivity of the physical cap tests -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.ALE

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open scoped ContDiff
variable {a b r s t w m d : ℝ} {u v : Spin} {x : Space4}

open EguchiHanson.PeriodForm OrthogonalSlice

variable {V Y : Space4 → Space4} {f g : Space4 → ℝ} {i j : Fin 4} {k : Fin 3}

variable {Q R : ℝ → Mat4} {C D L N : Mat4} {P G : Space4 → Mat4}

variable {B : ℝ → ℝ} {A : ℝ → Spin}

open AngularForms.FrameJet
variable {f g : ℝ → ℝ} {U W : ℝ → Spin} {z : ℝ}

open Kummer.PeriodFrame

def Testable (a : ℝ) (G : Space4 → Mat4) :=
  ∀ v, Integrable (fun y => test a v G (coords y)) (metricEndVolume a a)

theorem radial_integrable (ha : 0 < a) {M : ℝ → Mat4}
    (e : ∀ y ∈ chart 0, G y = inBasis (E (a^2) y) (M (rad (a^2) (y 0))))
    (k : ∀ v, IntegrableOn (fun r => shell a v (M r) r) (Ioi a)) :
    Testable a G := by
  intro v
  have g : (fun y => test a v G (coords y)) =ᵐ[metricEndVolume a a]
      fun y => radialValue a v M y.1 :=
    (ae_box ha).mono fun _ p => radial_test ha (coords_chart p) e
  apply Integrable.congr _ g.symm
  have h : Measurable radialJacobian := by unfold radialJacobian; fun_prop
  rw [endVolume_eq ha le_rfl,endMeasure,integrable_withDensity_iff h
    (ae_of_all _ (fun y => ENNReal.ofReal_lt_top))]
  apply ((k v).comp_fst angularLaw).congr
  have l : ∀ᵐ y ∂tailBase a, a<y.1 :=
    (Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioi a)) (ν:=angularLaw)).ae
      (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  filter_upwards [l] with y p
  have q := ha.trans p
  rw [shell,linkVolume_eq ha p,radialJacobian,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem baseline_integrable (ha : 0 < a) {H : ℝ → ℝ} {y : Spin}
    (q : ∀ᶠ j in 𝓝 z, HasDerivAt B (f j) j)
    (l : SpinRate (direction B f U) y z) (k : HasDerivAt H d t)
    (e : H t = B z) (h : B z = a^2) (V : ℝ) (W : ℝ → Spin) :
    Testable a (horizontalTerm B U H W V z t) := by
  refine radial_integrable (M:=residual a (f z) d V (U z) (W t) y) ha ?_
    (fun _ => density_integrable ha)
  intro x p
  have hp : 0 < B z := h.symm ▸ sq_pos_of_pos ha
  rw [horizontal_eq q l k e hp p V,h]
  rfl

theorem test_sub (a : ℝ) (v : Spin) (G P : Space4 → Mat4) (x : Space4) :
    test a v (G-P) x = test a v G x - test a v P x := by
  simp only [test,pair,Pi.sub_apply,Matrix.mul_sub,trace_sub]

theorem Testable.sub (h : Testable a G) (j : Testable a P) : Testable a (G-P) := by
  intro v
  simp only [test_sub]
  exact (h v).sub (j v)

theorem Testable.project_sub (h : Testable (Real.sqrt (magnitude v)) G)
    (j : Testable (Real.sqrt (magnitude v)) P) :
    project v (G-P) = project v G - project v P := by
  unfold project
  rw [←world_sub]
  congr 1
  funext i
  simp only [Pi.sub_apply,moment,test_sub,integral_sub (h _) (j _),sub_div]

end Ricci5.ALE
