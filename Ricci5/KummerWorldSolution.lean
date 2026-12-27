import Ricci5.KummerWorldGerm

/-! # Ricci flow in every transported chart -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.World

open Motion LocalMetric HeatGauge
variable {X : Type*} [TopologicalSpace X] {t s u T : ℝ}
  {p q : ℝ × X} {z y : Z} {x w : Space5} {a b : X}

variable {A B C : Tile X} {U : Set ℝ} {F G : Map}

open Metric
variable {f g : ℝ → X} {L : Atlas X U} {I K : Set ℝ}

variable {D : Strip X U} {σ : Space5 → X} {P Q : Space5 → Space5}

theorem vel_fixed (t : ℝ) (B : MetricMatrix) : Vel (fun _ => B) 0 t :=
  fun _ _ => hasDerivAt_const _ _

theorem static_velocity (q : Solution A.metric (t,P x)) :
    Vel (fun u => induced P A u x)
      ((-2:ℝ) • ((jac P x)ᵀ * ricciMatrix (A.metric t) (P x) * jac P x)) t := by
  have a : Vel (fun u => A.metric u (P x)) ((-2:ℝ) • ricciMatrix (A.metric t) (P x)) t :=
    q.equation
  have h := vel_fixed t (jac P x)
  have e := (h.trans.mul a).mul h
  simp only [transpose_zero,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    Matrix.mul_smul,Matrix.smul_mul] at e
  exact e

variable [CompactSpace X] [T2Space X]

theorem Ready.solution (r : Ready D s σ x) (hs : s ∈ U) (ht : t ∈ U) :
    Solution (metric D s σ) (t,x) := by
  obtain ⟨A,P,l⟩ := (show ∀ᶠ y in 𝓝 x, Admits D s σ y s from r).self_of_nhds.propagate hs ht
  have b := l.coordinate hs ht r
  have a := D.solves _ l.member _ l.here
  have d := l.near hs ht r
  refine ⟨b.source.at_point,fun i j => ?_,fun i j => ?_⟩
  · have e : ContDiffAt ℝ ∞ (P ∘ (@Prod.snd ℝ Space5)) (t,x) := l.smooth.comp _ contDiffAt_snd
    exact (pull_smooth (g:=A.metric) e a.smooth i j).congr_of_eventuallyEq
      (d.mono fun _ h => congrArg (fun M : MetricMatrix => M i j) h)
  · have w := static_velocity (A:=A) (P:=P) (x:=x) a
    rw [←b.ricci] at w
    have k : ContinuousAt (fun u : ℝ => (u,x)) t := by fun_prop
    exact (w i j).congr_of_eventuallyEq
      ((k.eventually d).mono fun _ e => congrArg (fun M : MetricMatrix => M i j) e)

end Ricci5.World
