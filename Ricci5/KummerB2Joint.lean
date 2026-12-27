import Ricci5.KummerB2Jet

/-! # Joint smoothness in marked parameters and transverse coordinates -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {U : Region Ω m} {f g : Field Ω m ι}
  {F G : Fin m → Field Ω m ι}

def Joint (U : Region Ω m) (R : ℝ) (f : Field Ω m ι) :=
  ∀ w j z, z ∈ U.dom w ×ˢ ball (0:X) R →
    ContDiffAt ℝ ∞ (fun t : Param m × X => f w t.1 j t.2) z

def Raw (U : Region Ω m) (R : ℝ) (f : Field Ω m ι) :=
  Joint U R f ∧ ∀ l, Spatial U R (param f l)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dirD (u : E → ℝ) (v : E) (x : E) := fderiv ℝ u x v
theorem dir_commute {u : E → ℝ} {x} (a : ContDiffAt ℝ ∞ u x) (v w) :
    dirD (dirD u v) w x = dirD (dirD u w) v x := by
  have hd := (a.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have eq (p q) : dirD (dirD u p) q x = fderiv ℝ (fderiv ℝ u) x q p := by
    unfold dirD
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [eq,eq]
  exact (a.isSymmSndFDerivAt (by simp)).eq _ _

namespace Joint
variable (h : Joint U R f) {w : Ω} {p : Param m} {x : X} {z : Param m × X}
include h

theorem smooth_p (a : p ∈ U.dom w) (b : x ∈ ball (0:X) R) (j) :
    ContDiffAt ℝ ∞ (fun q => f w q j x) p :=
  (h w j (p,x) ⟨a,b⟩).comp p (contDiffAt_id.prodMk (contDiffAt_const (c:=x)))

theorem smooth_x (a : p ∈ U.dom w) (b : x ∈ ball (0:X) R) (j) :
    ContDiffAt ℝ ∞ (f w p j) x :=
  (h w j (p,x) ⟨a,b⟩).comp x ((contDiffAt_const (c:=p)).prodMk contDiffAt_id)

theorem along_p (a : z ∈ U.dom w ×ˢ ball (0:X) R) (j i) :
    da f i w z.1 j z.2 =
      dirD (fun t : Param m × X => f w t.1 j t.2) (Pi.single i 1,0) z := by
  have d := ((h w j z a).differentiableAt (by simp)).hasFDerivAt
  have e := d.comp z.1 ((hasFDerivAt_id (𝕜:=ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1))
  exact congrArg (fun L : Param m →L[ℝ] ℝ => L (Pi.single i 1)) e.fderiv

theorem along_x (a : z ∈ U.dom w ×ˢ ball (0:X) R) (j i) :
    dx f i w z.1 j z.2 =
      dirD (fun t : Param m × X => f w t.1 j t.2) (0,Pi.single i 1) z := by
  have d := ((h w j z a).differentiableAt (by simp)).hasFDerivAt
  have e := d.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id (𝕜:=ℝ) z.2))
  exact congrArg (fun L : X →L[ℝ] ℝ => L (Pi.single i 1)) e.fderiv

theorem derivative (i) : Joint U R (da f i) := by
  intro w j z hz
  apply ContDiffAt.congr_of_eventuallyEq
    (((h w j z hz).fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const (c:=(Pi.single i (1:ℝ),(0:X)))))
  exact eventually_of_mem (((U.opens w).prod isOpen_ball).mem_nhds hz)
    fun _ ha => h.along_p ha _ _

theorem part (i) : Joint U R (dx f i) := by
  intro w j z hz
  apply ContDiffAt.congr_of_eventuallyEq
    (((h w j z hz).fderiv_right (m:=∞) (by simp)).clm_apply
      (contDiffAt_const (c:=((0:Param m),Pi.single i (1:ℝ)))))
  exact eventually_of_mem (((U.opens w).prod isOpen_ball).mem_nhds hz)
    fun _ ha => h.along_x ha _ _

theorem jets (l) : Joint U R (spatial f l) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.part i
end Joint
end Ricci5.Kummer.AxialGauge
