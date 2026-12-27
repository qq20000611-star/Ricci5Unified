import Ricci5.KummerMarkComponents
import Ricci5.KummerB4Classical
import Ricci5.KummerB4RicciForm
import Ricci5.Coordinates

/-! # The coordinate frame for the residual operator in arbitrary dimension -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix
abbrev R (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ} {x y z p : R n} {A H : Mat n} {g h : R n → Mat n} {i j k l : Fin n}

def unit (i : Fin n) : R n := Pi.single i 1

theorem expand (x : R n) : (∑ i, x i • unit i) = x := by
  funext j
  simp [unit,Finset.sum_apply,Pi.single_apply]

def standard (n : ℕ) : Frame (R n) (Fin n) where
  e := unit
  l := ContinuousLinearMap.proj
  expand := expand

def form (A : Mat n) : Form (R n) :=
  bundle (fun x => bundle (fun y => x ⬝ᵥ (A *ᵥ y))
    (by intro y z; rw [mulVec_add,dotProduct_add])
    (by intro r y; rw [mulVec_smul,dotProduct_smul]))
    (by intro x y; apply ContinuousLinearMap.ext; intro z
        simp only [bundle_apply,_root_.add_apply,add_dotProduct])
    (by intro r y; apply ContinuousLinearMap.ext; intro z
        simp only [bundle_apply,_root_.smul_apply,smul_dotProduct])

theorem apply (A : Mat n) (x y : R n) : form A x y = x ⬝ᵥ (A *ᵥ y) := rfl

theorem entry (A : Mat n) (i j : Fin n) : form A (unit i) (unit j) = A i j := by
  simp [apply,unit]

theorem row (A : Mat n) (i : Fin n) (x : R n) :
    form A (unit i) x = (A *ᵥ x) i := by simp [apply,unit]

end Ricci5.Spatial
