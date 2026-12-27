import Ricci5.KummerMotionPull
import Ricci5.KummerIntrinsicPull

/-! # Removing the connection trace gives the unnormalized Ricci flow -/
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

structure Solution (g : Family) (z : Z) : Prop where
  positive : (g z.1 z.2).PosDef
  smooth : ∀ i j, ContDiffAt ℝ ∞ (entry g i j) z
  equation : ∀ i j, HasDerivAt (fun u => g u z.2 i j) (-2 * ricci (g z.1) z.2 i j) z.1

theorem Gauged.regular (a : ∀ᶠ y in 𝓝 z, Gauged g y) : RegularAt (g z.1) z.2 := by
  have c : ContDiffAt ℝ ∞ (fun x => (z.1,x)) z.2 := by fun_prop
  exact ⟨(c.continuousAt.eventually a).mono fun _ h => h.positive,
    fun i j => ((a.self_of_nhds.smooth i j).comp z.2 c).of_le (by simp)⟩

def Basis (F : Map) (z : Z) := IsUnit (J F z).det

theorem straighten (a : ∀ᶠ y in 𝓝 (move F z), Gauged g y) (d : ContDiffAt ℝ ∞ F z)
    (b : Basis F z) (e : ∀ᶠ y in 𝓝 z, Follows F g y) :
    Solution (pull F g) z := by
  have u := a.self_of_nhds
  have v : RegularAt (g z.1) (sl F z.1 z.2) := Gauged.regular (z:=move F z) (g:=g) a
  have h := Intrinsic.pull_change (h:=g z.1) (P:=sl F z.1) (x:=z.2)
    ((sl_smooth d).of_le (by simp)) v b
  exact ⟨h.source.at_point,pull_smooth d u.smooth,pull_velocity u d e h⟩

end Ricci5.Motion
