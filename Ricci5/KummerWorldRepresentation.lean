import Ricci5.KummerWorldTransport

/-! # Propagating spatial coordinate germs without any loss of derivatives -/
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

structure Represents (D : Strip X U) (s : ℝ) (σ : Space5 → X) (x : Space5)
    (t : ℝ) (A : Tile X) (P : Space5 → Space5) : Prop where
  member : A ∈ D.tiles
  smooth : ContDiffAt ℝ ∞ P x
  unit : IsUnit (jac P x).det
  germ : ∀ᶠ y in 𝓝 x, (t,P y) ∈ A.target ∧ (t,D.go s t (σ y)) = A.point (t,P y)

def Admits (D : Strip X U) (s : ℝ) (σ : Space5 → X) (x : Space5) (t : ℝ) :=
  ∃ A P, Represents D s σ x t A P

theorem Atlas.basis (a : A ∈ L.tiles) (b : B ∈ L.tiles)
    (u : z ∈ A.target) (v : A.point z ∈ B.source) : Basis (A.trans B) z := by
  have e := (L.overlap A a B b z u v).metric
  have p := (L.solves A a z u).positive
  have k := congrArg Matrix.det e
  change (A.metric z.1 z.2).det = ((J (A.trans B) z)ᵀ * _ * J (A.trans B) z).det at k
  apply isUnit_iff_ne_zero.mpr
  intro r
  apply p.det_pos.ne'
  exact k.trans (by rw [det_mul,r,mul_zero])

namespace Represents
variable (r : Represents D s σ x t A P)
include r

theorem here : (t,P x) ∈ A.target := r.germ.self_of_nhds.1

theorem reads : (t,D.go s t (σ x)) = A.point (t,P x) := r.germ.self_of_nhds.2

theorem source : (t,D.go s t (σ x)) ∈ A.source := by rw [r.reads]; exact A.reads r.here

theorem writes : A.code (t,D.go s t (σ x)) = P x := by
  rw [r.reads]
  exact A.right _ r.here

theorem change (m : B ∈ D.tiles) (l : (t,D.go s t (σ x)) ∈ B.source) :
    Represents D s σ x t B (sl (A.trans B) t ∘ P) := by
  rw [r.reads] at l
  have q := D.overlap A r.member B m _ r.here l
  have c := sl_smooth q.smooth
  have j := D.toAtlas.basis r.member m r.here l
  refine ⟨m,c.comp x r.smooth,?_,?_⟩
  · rw [jac_comp (r.smooth.differentiableAt (by simp)) (c.differentiableAt (by simp)),det_mul]
    exact IsUnit.mul j r.unit
  have e : ContinuousAt (fun y => A.point (t,P y)) x :=
    (A.read_at r.here).comp (f:=fun y => (t,P y)) (continuousAt_const.prodMk r.smooth.continuousAt)
  filter_upwards [r.germ,e.eventually (B.openS.mem_nhds l)] with y w d
  rw [w.2]
  exact ⟨B.maps d,(B.inv d).symm⟩

end Represents

end Ricci5.World
