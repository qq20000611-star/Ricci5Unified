import Ricci5.KummerWorldMarking

/-! # Nonsingular coordinate representatives of diffeomorphisms -/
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

open scoped Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space5 M] [IsManifold 𝓘(ℝ,Space5) ∞ M]

open Manifold
local notation "I₅" => 𝓘(ℝ,Space5)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space5 N] [IsManifold I₅ ∞ N]

def display (f : M → N) (p : M) (q : N) (x : Space5) :=
  chartAt Space5 q (f ((chartAt Space5 p).symm x))

variable {p₀ : M} {q₀ : N} {d : Diffeomorph I₅ I₅ M N ∞}

theorem display_smooth {f : M → N} (v : ContMDiff I₅ I₅ ∞ f)
    (a : x ∈ (chartAt Space5 p₀).target)
    (b : f ((chartAt Space5 p₀).symm x) ∈ (chartAt Space5 q₀).source) :
    ContDiffAt ℝ ∞ (display f p₀ q₀) x := by
  have c := (contMDiff_iff.mp v).2 p₀ q₀
  rw [extChartAt_source] at c
  have n := (chartAt Space5 p₀).open_target.mem_nhds a
  have h : (extChartAt I₅ p₀).target ∈ 𝓝 x := by
    rw [extChartAt_target]
    exact inter_mem n (show range (⇑I₅) ∈ 𝓝 x from
      mem_of_superset univ_mem (fun y _ => ⟨y,rfl⟩))
  have e := v.continuous.continuousAt.comp ((chartAt Space5 p₀).symm.continuousAt a)
  exact c.contDiffAt (inter_mem h (e ((chartAt Space5 q₀).open_source.mem_nhds b)))

theorem display_unit (a : x ∈ (chartAt Space5 p₀).target)
    (b : d ((chartAt Space5 p₀).symm x) ∈ (chartAt Space5 q₀).source) :
    IsUnit (jac (display d p₀ q₀) x).det := by
  let P := chartAt Space5 p₀
  let Q := chartAt Space5 q₀
  have e := d.continuous.continuousAt.comp (P.symm.continuousAt a)
  have l : display d.symm q₀ p₀ ∘ display d p₀ q₀ =ᶠ[𝓝 x] id := by
    filter_upwards [P.open_target.mem_nhds a,e.eventually (Q.open_source.mem_nhds b)] with y h u
    change P (d.symm (Q.symm (Q (d (P.symm y))))) = y
    change d (P.symm y) ∈ Q.source at u
    rw [Q.left_inv u,d.symm_apply_apply,P.right_inv h]
  have t : d.symm (Q.symm (Q (d (P.symm x)))) ∈ P.source := by
    rw [Q.left_inv b,d.symm_apply_apply]
    exact P.map_target a
  have j := jac_near l
  rw [jac_comp ((display_smooth d.contMDiff a b).differentiableAt (by simp))
    ((display_smooth d.symm.contMDiff (Q.map_source b) t).differentiableAt (by simp)),jac_id] at j
  have e' := congrArg Matrix.det j
  rw [det_mul,det_one] at e'
  apply isUnit_iff_ne_zero.mpr
  intro b
  simp [b] at e'

end Ricci5.World
