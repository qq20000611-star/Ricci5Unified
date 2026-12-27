import Ricci5.KummerIntrinsicLocation

/-! # The reflected zero slice is totally geodesic -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric AdaptedGeometry
open scoped Matrix
variable {T : ℝ} {A G : ℝ → MetricField} {a : ℝ → ℝ}

open Intrinsic

theorem insert_zero : insertSlice (d:=4) 0 0 = 0 := by
  funext i
  cases i using Fin.cases <;> rfl

theorem line {d : ℕ} {f : CoordinateSpace d → ℝ} (k : DifferentiableAt ℝ f 0) (i : Fin d) :
    HasDerivAt (fun t : ℝ => f (t • (Pi.single i 1))) (partialDeriv f i 0) 0 := by
  have j : HasDerivAt (fun t : ℝ => t • (Pi.single i 1 : CoordinateSpace d))
      (Pi.single i 1) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i 1 : CoordinateSpace d)
  exact k.hasFDerivAt.comp_hasDerivAt_of_eq _ j (by simp)

theorem even_zero {d : ℕ} {f : CoordinateSpace d → ℝ} {i : Fin d}
    (k : DifferentiableAt ℝ f 0)
    (e : ∀ᶠ t : ℝ in 𝓝 0, f ((-t) • Pi.single i 1) = f (t • Pi.single i 1)) :
    partialDeriv f i 0 = 0 := by
  have g := line k i
  have m := g.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have u := g.unique (m.congr_of_eventuallyEq (e.mono fun _ t => t.symm))
  linarith

structure Mirror (g : MetricField) : Prop where
  tangents : ∀ i j : Fin 4, ∀ᶠ r : ℝ in 𝓝 0,
    g ((-r) • Pi.single 0 1) i.succ j.succ = g (r • Pi.single 0 1) i.succ j.succ
  mixed : ∀ i : Fin 4, ∀ᶠ x : Space4 in 𝓝 0, g (insertSlice 0 x) i.succ 0 = 0

variable {g h : MetricField} {F : Space5 → Space5}

theorem Mirror.shape (b : Mirror g) (l : Low g h F 0) (i j : Fin 4) :
    secondForm g 0 i j = 0 := by
  have d (k : Fin 4) : g 0 k.succ 0 = 0 := by
    have q := (b.mixed k).self_of_nhds
    rwa [insert_zero] at q
  have r : sliceShift (g 0) = 0 := by
    funext k
    simp [sliceShift,d,Matrix.mulVec,dotProduct]
  have p (a c : Fin 4) : partialDeriv (fun x => g x a.succ 0) c.succ 0 = 0 := by
    have t := partial_slice (z:=0) (p:=(0:Space4)) (f:=fun x => g x a.succ 0)
      (by rw [insert_zero]; exact (l.one _ _).differentiableAt one_ne_zero) c
    rw [insert_zero] at t
    rw [← t,partial_germ_eq (show (fun x => g (insertSlice 0 x) a.succ 0) =ᶠ[𝓝 0]
      fun _ => 0 from b.mixed a),partialDeriv_const]
  have q := even_zero (f:=fun x => g x i.succ j.succ)
    ((l.one _ _).differentiableAt one_ne_zero) (b.tangents i j)
  unfold secondForm normalCoeff
  rw [normal_shift l.pos,r]
  simp [firstKind,p,q]

theorem Mirror.flat (b : Mirror g) (l : Low g h F 0) :
    AdaptedGeometry.second g 0 = ⟨0,0,0⟩ := by
  have p : secondForm g 0 = 0 := funext fun i => funext fun j => b.shape l i j
  simp [AdaptedGeometry.second,p,components,formValue,Matrix.mulVec,dotProduct]

end Ricci5.Cliff
