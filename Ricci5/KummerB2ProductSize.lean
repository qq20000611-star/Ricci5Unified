import Ricci5.KummerB2ProductRows
import Ricci5.KummerB2NormalSize
import Ricci5.KummerB2HorizontalSize

/-! # Every component of the actual five-dimensional defect in the fixed chart -/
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

variable {C : ℝ}
local notation "O" => Observation U a C ι

def sizeFactor (r : ℝ) (j : Index5) : ℝ := Fin.cases 1 (fun _ => r) j

def productEntry (B : M.Correction U) (c : Ω → Param m → ℝ)
    (j k : Index5) (t : O) (x : X) :=
  Axis.E (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x j k /
    (sizeFactor (M.s t.w t.i) j * sizeFactor (M.s t.w t.i) k)

namespace Solved
variable (s : Solved (a:=a) (ν:=ν) B c)
  (h : M.Inputs U a) (v : ν < 2) (b : 0 ≤ C) [FlatShape]
include s h v b

theorem cross_entry (j : IX) : Estimate A.R (fun t : O => t.rate M.s ν)
    (fun t x => Axis.E (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x 0 j.succ /
      M.s t.w t.i) :=
  ((s.mixed_defect b j).add (Estimate.sum fun i =>
    (s.horizontal_defect h v b i j).right (s.physical_shift b i))).congr
      fun t _ hx => (Axis.row_mixed (s.identities t hx).regular (M.radius ..) j).symm

theorem first_entry : Estimate A.R (fun t : O => t.rate M.s ν)
    (fun t x => Axis.E (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x 0 0) :=
  ((s.normal_defect h v b).add (Estimate.sum fun i =>
    ((s.mixed_defect b i).add (s.cross_entry h v b i)).right (s.physical_shift b i))).congr
      fun t _ hx => (Axis.row_zero (s.identities t hx).regular (M.radius ..)).symm

theorem entries (j k : Index5) : Estimate A.R (fun t : O => t.rate M.s ν)
    (productEntry B c j k) := by
  unfold productEntry
  cases j using Fin.cases <;> cases k using Fin.cases
  · simpa [sizeFactor] using! s.first_entry h v b
  · rename_i k
    simpa [sizeFactor] using! s.cross_entry h v b k
  · rename_i j
    refine (s.cross_entry h v b j).congr ?_
    intro t x hx
    simp only [sizeFactor,Fin.cases_zero,Fin.cases_succ,mul_one]
    rw [Axis.E_symm (s.identities t hx).regular]
  · rename_i j k
    simpa [sizeFactor,sq,Axis.HH] using! s.horizontal_defect h v b j k
end Solved
end Marking
end Ricci5.Kummer.AxialGauge
