import Ricci5.KummerB2Joint

/-! # Schwarz symmetry and ordinary parameter derivatives of spatial jets -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}

theorem OnRegion.dx (e : OnRegion U R f g) (k) :
    OnRegion U R (AxialGauge.dx f k) (AxialGauge.dx g k) :=
  fun t _ hx => partial_germ_eq (Agree.near e t hx) k

theorem Joint.symm (a : Joint U R f) (i k) :
    OnRegion U R (da (dx f k) i) (dx (da f i) k) := by
  rintro ⟨b,j⟩ x hx
  let z := (b.p,x)
  have hz : z ∈ U.dom b.w ×ˢ ball (0:X) R := ⟨b.mem,hx⟩
  let v : Param m × X := (Pi.single i 1,0)
  let u : Param m × X := (0,Pi.single k 1)
  let y := fun t : Param m × X => f b.w t.1 j t.2
  have s := ((U.opens b.w).prod isOpen_ball).mem_nhds hz
  have ep : (fun t : Param m × X => da f i b.w t.1 j t.2) =ᶠ[𝓝 z] dirD y v :=
    eventually_of_mem s fun _ h => a.along_p h j i
  have ex : (fun t : Param m × X => dx f k b.w t.1 j t.2) =ᶠ[𝓝 z] dirD y u :=
    eventually_of_mem s fun _ h => a.along_x h j k
  change da (dx f k) i b.w z.1 j z.2 = dx (da f i) k b.w z.1 j z.2
  rw [(a.part k).along_p hz,(a.derivative i).along_x hz]
  unfold dirD
  rw [ex.fderiv_eq,ep.fderiv_eq]
  exact dir_commute (a b.w j z hz) u v

theorem Joint.swap (a : Joint U R f) (l) (i) :
    OnRegion U R (da (spatial f l) i) (spatial (da f i) l) := by
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons k l ih =>
    exact fun t x hx => ((a.jets l).symm i k t x hx).trans (ih.dx k t x hx)

theorem Joint.has (a : Joint U R f) (w) {p} (hp : p ∈ U.dom w) (j) {x}
    (hx : x ∈ ball (0:X) R) :
    HasFDerivAt (fun q => f w q j x) (lin (fun i => da f i w p j x)) p := by
  have d := (a.smooth_p hp hx j).differentiableAt (by simp)
  convert d.hasFDerivAt using 1
  ext v
  rw [lin_apply,expansion]
  simp only [da,partialDeriv,smul_eq_mul]

theorem Joint.has_jet (a : Joint U R f) (w) {p} (hp : p ∈ U.dom w) (j) {x}
    (hx : x ∈ ball (0:X) R) (l) :
    HasFDerivAt (fun q => spatial f l w q j x)
      (lin (fun i => spatial (da f i) l w p j x)) p := by
  have e : (fun i => da (spatial f l) i w p j x) =
      (fun i => spatial (da f i) l w p j x) :=
    funext fun i => (a.swap l i).atPoint hp _ hx
  rw [← e]
  exact (a.jets l).has w hp j hx

namespace Raw
theorem values (a : Raw U R f) : Spatial U R f := a.2 []
theorem derivative (a : Raw U R f) (i) : Raw U R (da f i) := by
  refine ⟨a.1.derivative i,fun l => Uniform.congr (a.2 (l++[i])) ?_⟩
  rintro ⟨b,j⟩ x _
  simp only [sample,param,da,diff_append,diff_cons,diff_nil]
end Raw
end Ricci5.Kummer.AxialGauge
