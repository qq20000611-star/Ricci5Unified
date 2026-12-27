import Ricci5.KummerMotionBox
import Ricci5.KummerMotionFrame

/-! # Local existence of smooth coordinate changes following the trace field -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.Motion

open LocalMetric HeatGauge
open LocalMetric.OrthogonalSlice (lieMetric)
local notation "∂₀" => partialDeriv

variable {f : Z → ℝ} {F G : Map} {g h : Family} {z y : Z} {x : Space5} {s t : ℝ}
  {i j : Index5}

def velocity (g : Family) : Map := fun z => -W (g z.1) z.2

def inverseEntry (g : Family) (i j : Index5) (z : Z) := (g z.1 z.2)⁻¹ i j

theorem symbol_smooth (a : Gauged g z)
    (b : ∀ i j, ContDiffAt ℝ ∞ (inverseEntry g i j) z) (l i j : Index5) :
    ContDiffAt ℝ ∞ (fun y : Z => christoffel (g y.1) y.2 l i j) z := by
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro k _
  exact (b l k).mul (((dx_smooth (a.smooth j k) i).add
    (dx_smooth (a.smooth i k) j)).sub (dx_smooth (a.smooth i j) k))

theorem velocity_smooth (a : Gauged g z)
    (b : ∀ i j, ContDiffAt ℝ ∞ (inverseEntry g i j) z) :
    ContDiffAt ℝ ∞ (velocity g) z :=
  ContDiffAt.neg (contDiffAt_pi.mpr fun l => ContDiffAt.sum (s:=Finset.univ) fun i _ =>
    ContDiffAt.sum (s:=Finset.univ) fun j _ => (b i j).mul (symbol_smooth a b l j i))

theorem Pair.basis (r : Pair F G) (z : Z) : Basis F z :=
  basis_inv r.direct.contDiffAt r.inverse.contDiffAt (Eventually.of_forall r.left)

theorem centered (a : ∀ᶠ y in 𝓝 z, Gauged g y)
    (b : ∀ᶠ y in 𝓝 z, ∀ i j, ContDiffAt ℝ ∞ (inverseEntry g i j) y) :
    ∃ F G, Pair F G ∧ sl F z.1 = id ∧ ∀ᶠ y in 𝓝 z, Follows F g y ∧ Solution (pull F g) y := by
  obtain ⟨V,d,k,p,c⟩ := extend (F:=velocity g) ((a.and b).mono fun y r =>
    velocity_smooth r.1 r.2)
  obtain ⟨q⟩ := orbits V d k p
  let F := q.travel z.1
  have e := q.diffeo z.1
  have f : move F z = z := Prod.ext rfl (q.start _ _)
  have w : Tendsto (move F) (𝓝 z) (𝓝 z) := by
    have l : Tendsto (move F) (𝓝 z) (𝓝 (move F z)) :=
      (move_smooth e.direct.contDiffAt).continuousAt
    rwa [f] at l
  have h : ∀ᶠ y in 𝓝 z, Follows F g y := by
    filter_upwards [w.eventually c] with y r
    have v := q.velocity z.1 y
    rw [r] at v
    exact hasDerivAt_pi.mp v
  refine ⟨F,_,e,funext (q.start z.1),?_⟩
  filter_upwards [h,eventually_eventually_nhds.mpr h,
    w.eventually (eventually_eventually_nhds.mpr a)] with y l m r
  exact ⟨l,straighten r e.direct.contDiffAt (e.basis y) m⟩

theorem gauge_change (a : ∀ᶠ y in 𝓝 z, Gauged g y)
    (b : ∀ᶠ y in 𝓝 z, ∀ i j, ContDiffAt ℝ ∞ (inverseEntry g i j) y) :
    ∃ F G, Pair F G ∧ move F z = z ∧ ∀ᶠ y in 𝓝 z, Follows F g y ∧ Solution (pull F g) y := by
  obtain ⟨F,G,d,e,w⟩ := centered a b
  exact ⟨F,G,d,Prod.ext rfl (congrFun e z.2),w⟩

end Ricci5.Motion
