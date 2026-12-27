import Ricci5.KummerWorldContinue

/-! # The metric in transported coordinates does not depend on the chosen tile -/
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

def induced (P : Space5 → Space5) (A : Tile X) : Family :=
  pull (P ∘ Prod.snd) A.metric

namespace Represents
variable (r : Represents D s σ x t A P)
include r

theorem same (q : Represents D s σ x t A Q) : P =ᶠ[𝓝 x] Q := by
  filter_upwards [r.germ,q.germ] with y l m
  have e := congrArg A.chart (l.2.symm.trans m.2)
  rw [A.self l.1,A.self m.1] at e
  exact congrArg Prod.snd e

theorem induced_eq (q : Represents D s σ x t B Q) : induced P A t x = induced Q B t x := by
  have a := r.change q.member q.source
  have f := q.same a
  have w : A.point (t,P x) ∈ B.source := r.reads ▸ q.source
  have b := D.overlap A r.member B q.member _ r.here w
  let F : Map := P ∘ Prod.snd
  have d : ContDiffAt ℝ ∞ F (t,x) := r.smooth.comp _ contDiffAt_snd
  have v := pull_comp (G:=A.trans B) d b.smooth B.metric
  have j : induced Q B t x = pull (A.trans B ∘ move F) B.metric t x := by
    change (jac Q x)ᵀ * B.metric t (Q x) * jac Q x = _
    rw [jac_near f,f.eq_of_nhds]
    rfl
  rw [j,v]
  exact congrArg (fun M => (jac P x)ᵀ * M * jac P x) b.metric

end Represents

open Classical in
def metric (D : Strip X U) (s : ℝ) (σ : Space5 → X) : Family :=
  fun t x => if q : Admits D s σ x t then induced q.choose_spec.choose q.choose t x else 0

theorem Represents.value (r : Represents D s σ x t A P) :
    metric D s σ t x = induced P A t x := by
  have v : Admits D s σ x t := ⟨A,P,r⟩
  rw [metric,dite_eq_left v]
  exact v.choose_spec.choose_spec.induced_eq r

end Ricci5.World
