import Ricci5.KummerB2AffineShift
import Ricci5.KummerB2AffineBlock

/-! # Moving markings in B2

The time component of the coordinate change contributes F_t. The z component
F_z cancels exactly when pushing forward the unit normal. -/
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

open OrthogonalSlice (lieMetric)
variable {T : V → V} {b : Fin 2 → V} {F : X → X} {R : Fin 2 → Maps}

def chartVelocity (F : X → X) (R : Fin 2 → Maps) (x : X) (l : Fin 2) :=
  deriv (fun t => F (R l t x)) 0

structure AffineDescent (B : M.Correction U) (c : Ω → Param m → ℝ)
    (w w' : Ω) (P P' : Param 2 → Param m) (u u' : Param 2)
    (i k : ι) (F : X → X) (R : Fin 2 → Maps) (x : X) : Prop where
  rate : ∀ l, HasDerivAt (fun t => F (R l t x))
    (J F x *ᵥ pathLift (B.vector w i) P u l x - pathLift (B.vector w' k) P' u' l (F x)) 0
  shifts : ∀ l, J F x *ᵥ pathLift (B.vector w i) P u l x =
    pathLift (B.vector w' k) P' u' l (F x) + chartVelocity F R x l
  metric : ∀ v r,
    v ⬝ᵥ (Axis.product (M.fibre c w i) (B.vector w i) P u x *ᵥ r) =
    Axis.movingPush (J F x) (chartVelocity F R x 0) v ⬝ᵥ
      (Axis.product (M.fibre c w' k) (B.vector w' k) P' u' (F x)
        *ᵥ Axis.movingPush (J F x) (chartVelocity F R x 0) r)
  time : Axis.movingPush (J F x) (chartVelocity F R x 0) (Axis.gauge (B.vector w i) P u x) =
    Axis.gauge (B.vector w' k) P' u' (F x) + Fin.cons (0:ℝ) (chartVelocity F R x 1)
  unit : Axis.movingPush (J F x) (chartVelocity F R x 0)
      (normal (Axis.product (M.fibre c w i) (B.vector w i) P u x)) =
    normal (Axis.product (M.fibre c w' k) (B.vector w' k) P' u' (F x))

variable [FlatShape] (h : Conclusion Q B c V₀) (j : Path U w P u) (j' : Path U w' P' u')
    (e : M.Moving c T b w w' P P' u u')
include h j j' e
variable (r : M.MovingLink c T b w w' P P' u u' i k F R x)
include r

/-- Naturality under a moving marking in either base direction. -/
theorem _root_.Ricci5.Kummer.b2_moving :
    AffineDescent B c w w' P P' u u' i k F R x := by
  have a := r.chart h j j'
  have t (l : Fin 2) : J F x *ᵥ pathLift (B.vector w i) P u l x =
      pathLift (B.vector w' k) P' u' l (F x) + chartVelocity F R x l := by
    rw [chartVelocity,(r.rate h j j' e l).deriv,add_sub_cancel]
  refine ⟨r.rate h j j' e,t,?_,?_,?_⟩
  · rw [Axis.product_eq,Axis.product_eq]
    exact Axis.moving_pull a.source.at_point a.target.at_point a.metric.self_of_nhds (t 0)
  · rw [Axis.gauge_eq,Axis.gauge_eq,Axis.moving_cons,zero_smul,add_zero,t]
    funext y
    cases y using Fin.cases <;> simp
  · rw [Axis.product_eq,Axis.product_eq,normal,normal,assemble_shift a.source.at_point,
      assemble_shift a.target.at_point,Axis.moving_cons,Matrix.mulVec_neg,t,one_smul]
    congr 1
    abel


end Marking
end Ricci5.Kummer.AxialGauge
