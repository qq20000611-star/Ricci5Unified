import Ricci5.KummerB2AffineEq

/-! # Affine transformation of the two intrinsic vector fields -/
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

variable [FlatShape] (h : Conclusion Q B c V₀) (j : Path U w P u) (j' : Path U w' P' u')
    (e : M.Moving c T b w w' P P' u u')
include h j j' e
variable (r : M.MovingLink c T b w w' P P' u u' i k F R x)
include r

theorem MovingLink.shift (l : Fin 2) :
    J F x *ᵥ pathLift (B.vector w i) P u l x =
      pathLift (B.vector w' k) P' u' l (F x) + J F x *ᵥ generator (R l) x := by
  have a := r.chart h j j'
  have m := congrArg (fun v => M.cov w i v x) (e.dual h j j' l)
  rw [← B.path_lower _ _ _ _ _ _ _ r.source,map_add,Pi.add_apply,(r.pull _).self_of_nhds,
    pullForm,← B.path_lower _ _ _ _ _ _ _ r.target,(r.velocity _).self_of_nhds] at m
  simp only [lowerField,a.metric.self_of_nhds,← mulVec_mulVec] at m
  have t := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_transpose _ a.jac_unit))
  have d := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr a.target.at_point.det_pos.ne'.isUnit)
  apply d
  apply t
  rw [Matrix.mulVec_add,Matrix.mulVec_add]
  exact m

theorem MovingLink.rate (l : Fin 2) :
    HasDerivAt (fun t => F (R l t x))
      (J F x *ᵥ pathLift (B.vector w i) P u l x -
        pathLift (B.vector w' k) P' u' l (F x)) 0 := by
  rw [r.shift h j j' e,add_sub_cancel_left]
  exact (r.change l).marked_rate (r.smooth.self_of_nhds.differentiableAt (by simp))


end Marking
end Ricci5.Kummer.AxialGauge
