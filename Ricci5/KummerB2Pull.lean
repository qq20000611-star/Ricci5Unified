import Ricci5.KummerB2RicciChange
import Ricci5.KummerB2Partial

/-! # Pulling a smooth four-dimensional metric back by a local chart -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

section Matrices
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
  {A B : E → Mx} {r : WithTop ℕ∞}

def MatC (r : WithTop ℕ∞) (A : E → Mx) (z : E) :=
  ∀ i j, ContDiffAt ℝ r (fun y => A y i j) z

theorem MatC.transpose (a : MatC r A z) : MatC r (fun y => (A y)ᵀ) z :=
  fun i j => a j i
theorem MatC.mul (a : MatC r A z) (b : MatC r B z) :
    MatC r (fun y => A y * B y) z :=
  fun i j => ContDiffAt.sum (s:=Finset.univ) (fun k _ => (a i k).mul (b k j))
theorem MatC.det (a : MatC r A z) : ContDiffAt ℝ r (fun y => (A y).det) z := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum (fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod (fun i _ => a (σ i) i)))

theorem MatC.unit (a : MatC r A z) (b : IsUnit (A z).det) :
    ∀ᶠ y in 𝓝 z, IsUnit (A y).det :=
  (a.det.continuousAt.eventually_ne (isUnit_iff_ne_zero.mp b)).mono fun _ k => k.isUnit
end Matrices

def pb (F : X → X) (g : X → Mx) (z : X) : Mx := (jac F z)ᵀ * g (F z) * jac F z

theorem pb_pos {G J : Mx} (h : G.PosDef) (a : IsUnit J.det) :
    (Jᵀ*G*J).PosDef := by
  have k := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det J).mpr a)
  simpa only [show Jᴴ=Jᵀ by ext i j; simp] using! h.conjTranspose_mul_mul_same k

variable [shape : FlatShape]

theorem change (d : ContDiffAt ℝ 3 F x) (a : IsUnit (jac F x).det)
    (h : RegularAt g (F x)) : MetricChangeAt (pb F g) g F x := by
  have j : MatC 2 (jac F) x := jac_smooth d
  have k : MatC 2 (fun y => g (F y)) x :=
    fun i l => (h.smooth i l).comp x (d.of_le (by norm_num))
  refine ⟨⟨?_,(j.transpose.mul k).mul j⟩,h,d,EventuallyEq.rfl⟩
  exact ((d.continuousAt.eventually h.positive).and (j.unit a)).mono fun _ b => pb_pos b.1 b.2

theorem pb_ricci (d : ContDiffAt ℝ 3 F x) (a : IsUnit (jac F x).det)
    (h : RegularAt g (F x)) (z : ∀ i j, fibreRicci g (F x) i j = 0) (i j) :
    fibreRicci (pb F g) x i j = 0 := by
  have e : ricciMatrix g (F x) = 0 := by ext u v; exact z _ _
  have y := (change d a h).ricci
  rw [e,Matrix.mul_zero,Matrix.zero_mul] at y
  exact congrFun (congrFun y i) j

end Local
end Ricci5.Kummer.AxialGauge
