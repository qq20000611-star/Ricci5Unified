import Ricci5.KummerB3Clock
import Ricci5.KummerB3DriftBound
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The transformed scalar equation in the translated axial coordinate -/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection

def spaceD (u : Axial → ℝ) (x : Axial) := deriv (fun z => u (z,x.2)) x.1
def timeD (u : Axial → ℝ) (x : Axial) := deriv (fun t => u (x.1,t)) x.2
def spaceDD (u : Axial → ℝ) (x : Axial) := spaceD (spaceD u) x

def scalarOp (u : Axial → ℝ) (x : Axial) (c d : ℝ) :=
  timeD u x - c*spaceDD u x - d*spaceD u x

theorem gradient_apply {u : Axial → ℝ} {x : Axial} {A : Axial →L[ℝ] ℝ}
    (h : HasFDerivAt u A x) (v : Axial) :
    A v = spaceD u x*v.1 + timeD u x*v.2 := by
  have a : spaceD u x = A (1,0) := by
    exact (h.comp_hasDerivAt x.1
      ((hasDerivAt_id' x.1).prodMk (hasDerivAt_const x.1 x.2))).deriv
  have b : timeD u x = A (0,1) := by
    exact (h.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' x.2))).deriv
  have k : v.1 • ((1,0) : Axial) + v.2 • ((0,1) : Axial) = v := by ext <;> simp
  rw [a,b,← k,map_add,map_smul,map_smul]
  simp [mul_comm]

namespace Clock
variable (b : Clock) {α M : ℝ} (d₀ : Axial → ℝ)

def divided (x : Axial) := d₀ (x.1,b.inverse x.2) / b.c (b.inverse x.2)

variable (D : Drift (b.τ b.U) (b.τ b.T) α M (b.divided d₀))

def translated (x : Axial) : Axial := (x.1+D.q x.2,b.inverse x.2)

theorem translated_space (u : Axial → ℝ) (x : Axial) :
    spaceD (u ∘ b.translated d₀ D) x = spaceD u (b.translated d₀ D x) := by
  unfold spaceD translated
  simp only [Function.comp_apply]
  exact deriv_comp_add_const (fun z => u (z,b.inverse x.2)) (D.q x.2) x.1

theorem translated_space₂ (u : Axial → ℝ) (x : Axial) :
    spaceDD (u ∘ b.translated d₀ D) x = spaceDD u (b.translated d₀ D x) := by
  have e : spaceD (u ∘ b.translated d₀ D) = spaceD u ∘ b.translated d₀ D :=
    funext (b.translated_space d₀ D u)
  rw [spaceDD,e,b.translated_space]; rfl

theorem translated_time (u : Axial → ℝ) (x : Axial) (hx : x.2 ∈ Ioo (b.τ b.U) (b.τ b.T))
    (hu : DifferentiableAt ℝ u (b.translated d₀ D x)) :
    timeD (u ∘ b.translated d₀ D) x =
      spaceD u (b.translated d₀ D x) * (-b.divided d₀ (D.q x.2,x.2)) +
        timeD u (b.translated d₀ D x)*(b.c (b.inverse x.2))⁻¹ := by
  let A := fderiv ℝ u (b.translated d₀ D x)
  have h : HasFDerivAt u A (b.translated d₀ D x) := hu.hasFDerivAt
  have ht := h.comp_hasDerivAt x.2 (((D.solves hx).const_add x.1).prodMk
    (b.inverse_derivative hx))
  exact ht.deriv.trans (gradient_apply h _)

/-- If the original projected residual equals scalarOp minus F, the new
forcing and the residual are both divided by c₀. -/
theorem change (u : Axial → ℝ) (x : Axial) (hx : x.2 ∈ Ioo (b.τ b.U) (b.τ b.T))
    (hu : DifferentiableAt ℝ u (b.translated d₀ D x)) (F R : ℝ)
    (h : R = scalarOp u (b.translated d₀ D x)
      (b.c (b.inverse x.2)) (d₀ (b.translated d₀ D x)) - F) :
    R/b.c (b.inverse x.2) = scalarOp (u ∘ b.translated d₀ D) x 1 (D.anchored x)
      - F/b.c (b.inverse x.2) := by
  have hc := b.pos.trans_le (b.range _ (b.open_mem hx)).1
  rw [h,scalarOp,scalarOp,b.translated_time _ D _ _ hx hu,b.translated_space₂,
    b.translated_space,Drift.anchored]
  unfold divided translated
  dsimp only
  field_simp
  ring!

end Clock
end Ricci5.Kummer.Projection
