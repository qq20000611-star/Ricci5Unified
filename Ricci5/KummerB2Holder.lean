import Ricci5.KummerB2Estimate
import Mathlib.Data.Set.Finite.List

/-! # A single transverse Hölder constant for every component and derivative through order k -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {I J : Type*} {R α : ℝ} {d : I → ℝ} {F : J → I → X → ℝ}

/-- One constant on each smaller chart controls the physical entries
and their Hölder oscillations, simultaneously in indices and in all
ordered partial derivatives through order k. -/
def Holder (R : ℝ) (k : ℕ) (α : ℝ) (d : I → ℝ) (F : J → I → X → ℝ) :=
  ∀ r ∈ Ioo (0:ℝ) R, ∃ C ≥ 0, ∀ j (l : List IX), l.length ≤ k →
    OnCube r α (fun i x => diff l (F j i) x / d i) C

theorem Estimate.holder_all [Finite J] (h : ∀ j, Estimate R d (F j))
    (k) (a : α ∈ Ioo (0:ℝ) 1) : Holder R k α d F := by
  intro r hr
  let L := {l : List IX | l.length ≤ k}
  let _ : Finite L := List.finite_length_le IX k
  have e (b : J × L) : Bounded R α (fun i x => diff b.2.val (F b.1 i) x / d i) :=
    (h _).holder b.2.val a.1 a.2.le
  obtain ⟨C,c,b⟩ := Bounded.finite e hr
  exact ⟨C,c,fun j l hl => b (j,⟨l,hl⟩)⟩

variable {m : ℕ} {Ω ι : Type*} {U : Region Ω m} {a : Ω → ι → ℝ}
  {g : J → Field Ω m ι}

theorem Rated.holder_all [Finite J] (h : ∀ j, Rated U R a (g j))
    (p : List (Fin m)) (k : ℕ) (b : α ∈ Ioo (0:ℝ) 1) :
    Holder R k α (fun t : U.Pt × ι => a t.1.w t.2) (fun j => sample U (param (g j) p)) :=
  Estimate.holder_all (fun j => Mixed.values ((h j).parameters p)) k b

end Ricci5.Kummer.AxialGauge
