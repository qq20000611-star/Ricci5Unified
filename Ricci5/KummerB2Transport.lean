import Ricci5.KummerB2Deck

/-! # Equivariance of the intrinsic shifts from uniqueness -/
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
variable [FlatShape] (s : Solved (a:=a) (ν:=ν) B c)
    (j : Admissible U w P u) (j' : Admissible U w' P' u')
    (e : M.Matches c T w w' P P' u u')
include s j j' e

theorem transport (z : Fin 2) {v : V} (q : M.Equation c w' P' u' z v) :
    M.Equation c w P u z (T v) := by
  intro i x hx
  obtain ⟨k,F,r⟩ := e i x hx
  have a := r.change s j j'
  have d := changeRate_diff (s.regular (i:=k) j'.mem r.right j'.smooth) z
  rw [roughOne_germ _ (r.field v),rough a (v:=M.cov w' k v) (M.cov_c2 w' k v _ r.right),
    bianchi_change a d (r.derivative s j j' z),pullForm,pullForm,q _ _ r.right]

theorem equivariant (sep : M.Separated) (z : Fin 2) :
    B.dual c w P u z = T (B.dual c w' P' u' z) :=
  ((s.unique j.smooth j.mem sep z _).mp
    (transport s j j' e z (s.dual j'.smooth j'.mem z))).symm

theorem Link.shift (sep : M.Separated) (r : M.Link c T w w' P P' u u' i k F x)
    (z : Fin 2) :
    J F x *ᵥ pathLift (B.vector w i) P u z x =
      pathLift (B.vector w' k) P' u' z (F x) := by
  have a := r.change s j j'
  have b := congrArg (fun v => M.cov w i v x) (equivariant s j j' e sep z)
  rw [← B.path_lower _ _ _ _ _ _ _ r.left,(r.field _).self_of_nhds,pullForm,
    ← B.path_lower _ _ _ _ _ _ _ r.right,lowerField,lowerField,a.metric.self_of_nhds] at b
  rw [← mulVec_mulVec,← mulVec_mulVec] at b
  have t := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_transpose _ a.jac_unit))
  have d := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr a.target.at_point.det_pos.ne'.isUnit)
  exact d (t b)

end Marking
end Ricci5.Kummer.AxialGauge
