import Ricci5.KummerB2Conclusion
import Ricci5.KummerB2AffineRate

/-! # Varying a marked metric along a smooth axial germ -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m : ℕ} {Ω ι Λ : Type*}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {A : Atlas Λ ι V}

namespace Marking
variable {M : Marking A Ω m} {a : Ω → ℝ} {c : Ω → Param m → ℝ}

open MeasureTheory
open Schauder.SecondOrder.Change
open Local
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {ρ : Radii a M.s}
  {vol : M.Volumes U ρ Y} {Q : Geometry vol}
  {B : M.Correction U} {V₀ : ℝ}
  {w w' : Ω} {P P' : Param 2 → Param m} {u u' : Param 2}
  {i k : ι} {x : X}
local notation "J" => Schauder.SecondOrder.Change.jac


def ray (u : Param 2) (l : Fin 2) (t : ℝ) : Param 2 := u + t • Pi.single l 1
@[simp] theorem ray_zero (u : Param 2) (l : Fin 2) : ray u l 0 = u := by simp [ray]

structure Path (U : Region Ω m) (w : Ω) (P : Param 2 → Param m) (u : Param 2) : Prop where
  smooth : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ P y
  mem : P u ∈ U.dom w

theorem Path.admissible (j : Path U w P u) : Admissible U w P u :=
  ⟨j.smooth.self_of_nhds.of_le (by simp),j.mem⟩

def curve (M : Marking A Ω m) (c : Ω → Param m → ℝ) (w : Ω) (P : Param 2 → Param m)
    (u : Param 2) (l : Fin 2) (i : ι) (t : ℝ) := M.fibre c w i (P (ray u l t))

variable (h : Conclusion Q B c V₀) (j : Path U w P u)
include h j in
theorem Conclusion.vary (l : Fin 2) (i x) (hx : x ∈ ball 0 A.R) :
    Vary (M.fibre c w i (P u)) (changeRate (M.fibre c w i) P u l) (M.curve c w P u l i) x := by
  let r := ray u l
  have d : ContDiff ℝ ∞ r := by unfold r ray; fun_prop
  have t : Tendsto (fun y : TX => r y.1) (𝓝 (0,x)) (𝓝 u) := by
    simpa only [r,Function.comp_apply,ray_zero] using! (d.continuous.comp continuous_fst).tendsto ((0:ℝ),x)
  have k := j.smooth.self_of_nhds.continuousAt
  let Φ := fun y : TX => (P (r y.1),y.2)
  have m : Tendsto Φ (𝓝 (0,x)) (𝓝 (P u,x)) := (k.tendsto.comp t).prodMk_nhds continuousAt_snd
  have q : ∀ᶠ y in 𝓝 ((0:ℝ),x), Φ y ∈ U.dom w ×ˢ ball 0 A.R :=
    m.eventually (((U.opens w).prod isOpen_ball).eventually_mem ⟨j.mem,hx⟩)
  refine ⟨by simp [curve],?_,q.mono fun _ e => h.factor.fibre_pos w _ e.1 i _ e.2,
    q.mono fun _ e => h.ricci w _ e.1 i _ e.2,?_⟩
  · intro a b
    filter_upwards [q,t.eventually j.smooth] with y hy p
    have s : ContDiffAt ℝ ∞ Φ y :=
      (p.comp y (d.contDiffAt.comp _ contDiffAt_fst)).prodMk contDiffAt_snd
    exact (((h.metric a b).joint w i (Φ y) hy).comp y s).const_smul (M.s w i ^ 2)
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  intro a b
  have d' := ((h.paths w P u j.admissible).exact_defect i y hy).regular.marked.point
  exact partial_line ((d'.param a b).comp u d'.phase) l


end Marking
end Ricci5.Kummer.AxialGauge
