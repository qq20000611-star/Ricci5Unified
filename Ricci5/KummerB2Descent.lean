import Ricci5.KummerB2Block

/-! # Deck covariance, including the vertical time gauge and the unit normal -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

variable {B : M.Correction U} {w : Ω} {P : Param 2 → Param m} {u : Param 2}

open Schauder.SecondOrder.Change
variable {w' : Ω} {P' : Param 2 → Param m} {u' : Param 2}
  {T : V → V} {F : X → X} {i k : ι} {x : X}

local notation "J" => Schauder.SecondOrder.Change.jac

/-- The transformation laws on a chart of the mapping torus. -/
structure Descends (B : M.Correction U) (c : Ω → Param m → ℝ)
    (w w' : Ω) (P P' : Param 2 → Param m) (u u' : Param 2)
    (i k : ι) (F : X → X) (x : X) : Prop where
  shifts : ∀ z, J F x *ᵥ pathLift (B.vector w i) P u z x =
      pathLift (B.vector w' k) P' u' z (F x)
  metric : ∀ v r,
    v ⬝ᵥ (Axis.product (M.fibre c w i) (B.vector w i) P u x *ᵥ r) =
    Axis.push (J F x) v ⬝ᵥ (Axis.product (M.fibre c w' k) (B.vector w' k) P' u' (F x)
      *ᵥ Axis.push (J F x) r)
  time : Axis.push (J F x) (Axis.gauge (B.vector w i) P u x) =
    Axis.gauge (B.vector w' k) P' u' (F x)
  unit : Axis.push (J F x) (normal (Axis.product (M.fibre c w i) (B.vector w i) P u x)) =
    normal (Axis.product (M.fibre c w' k) (B.vector w' k) P' u' (F x))

variable [FlatShape] (s : Solved (a:=a) (ν:=ν) B c)
    (j : Admissible U w P u) (j' : Admissible U w' P' u')
    (e : M.Matches c T w w' P P' u u')
include s j j' e

theorem descent (sep : M.Separated) (r : M.Link c T w w' P P' u u' i k F x) :
    Descends B c w w' P P' u u' i k F x := by
  have a := r.change s j j'
  have t := r.shift s j j' e sep
  refine ⟨t,?_,?_,?_⟩
  · rw [Axis.product_eq,Axis.product_eq]
    exact Axis.block_pull a.source.at_point a.target.at_point a.metric.self_of_nhds (t 0)
  · rw [Axis.gauge_eq,Axis.gauge_eq,Axis.push_cons,t]
  · rw [Axis.product_eq,Axis.product_eq,normal,normal,assemble_shift a.source.at_point,
      assemble_shift a.target.at_point,Axis.push_cons,Matrix.mulVec_neg,t]

end Marking
end Ricci5.Kummer.AxialGauge
