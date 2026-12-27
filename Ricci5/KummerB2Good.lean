import Ricci5.KummerB2Quadratic

/-! # Calculus of uniform parameter jets on an open region -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g h : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}

namespace OnRegion
theorem atPoint (e : OnRegion U R f g) {w p} (a : p ∈ U.dom w) (j) {x}
    (b : x ∈ ball (0:X) R) : f w p j x = g w p j x :=
  e (⟨w,p,a⟩,j) _ b

theorem symm (e : OnRegion U R f g) : OnRegion U R g f := fun t x hx => (e t x hx).symm

theorem da (e : OnRegion U R f g) (i) :
    OnRegion U R (AxialGauge.da f i) (AxialGauge.da g i) := by
  rintro ⟨a,j⟩ x hx
  exact partial_germ_eq (eventually_of_mem ((U.opens _).mem_nhds a.mem)
    fun _ hp => e.atPoint hp j hx) i
end OnRegion

theorem Basic.congr (z : Basic U R f) (e : OnRegion U R f g) : Basic U R g := by
  refine ⟨Uniform.congr z.values e,Uniform.congr z.lipschitz ?_⟩
  rintro ⟨a,j⟩ x hx
  simp only [slope,before,after,e.atPoint a.hp j hx,e.atPoint a.hq j hx]

theorem Second.congr (z : Second U R f F) (e : OnRegion U R f g)
    (c : ∀ i, OnRegion U R (F i) (G i)) : Second U R g G := by
  apply Uniform.congr z
  rintro ⟨a,j⟩ x hx
  simp only [rem,tangent,before,after,e.atPoint a.hp j hx,e.atPoint a.hq j hx]
  have eq : ∀ i, F i a.w a.p j x = G i a.w a.p j x := fun i => (c i).atPoint a.hp _ hx
  simp_rw [eq]

namespace Spatial
theorem before (z : Spatial U R f) : Uniform R (AxialGauge.before U f) :=
  Uniform.comp z (fun t : U.Edge × ι => (t.1.left,t.2))
theorem after (z : Spatial U R f) : Uniform R (AxialGauge.after U f) :=
  Uniform.comp z (fun t : U.Edge × ι => (t.1.right,t.2))
theorem smooth (z : Spatial U R f) (w) {p} (hp : p ∈ U.dom w) (j) {x}
    (hx : x ∈ ball (0:X) R) : ContDiffAt ℝ ∞ (f w p j) x :=
  Uniform.smooth z (⟨w,p,hp⟩,j) _ hx
theorem part (z : Spatial U R f) (i) : Spatial U R (dx f i) :=
  Uniform.derivative z i
end Spatial

namespace Good

theorem basic (z : Good U R n f) : Basic U R f := by
  cases n with
  | zero => exact z
  | succ n => exact z.1

theorem values (z : Good U R n f) : Spatial U R f := z.basic.values
theorem lipschitz (z : Good U R n f) : Slope U R f := z.basic.lipschitz
theorem second (z : Good U R (n+1) f) : Second U R f (da f) := z.2.1
theorem derivative (z : Good U R (n+1) f) (i) : Good U R n (da f i) := z.2.2 i

theorem congr (z : Good U R n f) (e : OnRegion U R f g) : Good U R n g := by
  induction n generalizing f g with
  | zero => exact z.basic.congr e
  | succ n ih => exact ⟨z.basic.congr e,z.second.congr e e.da,
      fun i => ih (z.derivative i) (e.da i)⟩

theorem step (a : Basic U R f) (b : Second U R f F) (c : ∀ i, Good U R n (F i)) :
    Good U R (n+1) f :=
  ⟨a,b.congr (fun _ _ _ => rfl) (fun i => (b.identify i).symm),
    fun i => (c i).congr (b.identify i).symm⟩

theorem down (z : Good U R (n+1) f) : Good U R n f := by
  induction n generalizing f with
  | zero => exact z.basic
  | succ n ih => exact ⟨z.basic,z.second,fun i => ih (z.derivative i)⟩

theorem mono (z : Good U R n f) (le : k ≤ n) : Good U R k f := by
  induction le with
  | refl => exact z
  | step _ ih => exact ih z.down

end Good
end Ricci5.Kummer.AxialGauge
