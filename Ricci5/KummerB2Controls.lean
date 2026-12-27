import Ricci5.KummerB2Holder
import Ricci5.KummerB2ProductSize

/-! # Physical Hölder estimates in B2 -/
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

def VectorEstimate (B : M.Correction U) (a : Ω → ℝ) (ν : ℝ) :=
  ∀ (J : List (Fin m)) (k : ℕ) (α : ℝ), α ∈ Ioo (0:ℝ) 1 →
    Holder A.R (k+2) α (fun t : U.Pt × ι => speed a M.s ν t.1.w t.2)
      (fun (j : Fin m × IX) => sample U (param
        (fun w p i x => M.s w i * B.vector w i j.1 p x j.2) J))

def ModeEstimate (B : M.Correction U) (c : Ω → Param m → ℝ) (a : Ω → ℝ) (ν : ℝ) :=
  ∀ (J : List (Fin m)) (k : ℕ) (α : ℝ), α ∈ Ioo (0:ℝ) 1 →
    Holder A.R k α (fun t : U.Pt × ι => target a M.s ν t.1.w t.2)
      (fun (j : Fin m × IX × IX) => sample U (param
        (fun w p i x => B.K c w i j.1 p x j.2.1 j.2.2 / (M.s w i)^2) J))

def DefectEstimate (B : M.Correction U) (c : Ω → Param m → ℝ) (a : Ω → ℝ) (ν : ℝ) :=
  ∀ C : ℝ, 0 ≤ C → ∀ (k : ℕ) (α : ℝ), α ∈ Ioo (0:ℝ) 1 →
    Holder A.R k α (fun t : Observation U a C ι => t.rate M.s ν)
      (fun j : Index5 × Index5 => productEntry B c j.1 j.2)

structure Estimates (B : M.Correction U) (c : Ω → Param m → ℝ) (a : Ω → ℝ) (ν : ℝ) : Prop where
  vector : VectorEstimate B a ν
  mode : ModeEstimate B c a ν
  defect : DefectEstimate B c a ν
  normal : ∀ C : ℝ, 0 ≤ C →
    Estimate A.R (fun t : Observation U a C ι => (t.weight M.s ν*t.freq)^2)
      (fun t x => Axis.NN (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x)
  horizontal : ∀ C : ℝ, 0 ≤ C → ∀ i j,
    Estimate A.R (fun t : Observation U a C ι => t.weight M.s ν*t.freq^2)
      (fun t x => Axis.HH (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x i j /
        (M.s t.w t.i)^2)
  mixed : ∀ C : ℝ, 0 ≤ C → ∀ j,
    Estimate A.R (fun t : Observation U a C ι => t.rate M.s ν)
      (fun t x => Axis.NH (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x j /
        M.s t.w t.i)

theorem Solved.estimates [FlatShape] (s : Solved (a:=a) (ν:=ν) B c)
    (h : M.Inputs U a) (v : ν < 2) : Estimates B c a ν := by
  refine ⟨?_,?_,?_,fun C b => (s.strong_normal h v b).cast (fun _ => (sq _).symm),
    fun _ b => s.strong_horizontal h v b,fun _ b => s.mixed_defect b⟩
  · intro J k α hα
    exact Rated.holder_all
      (g:=fun j : Fin m × IX => fun w p i x => M.s w i * B.vector w i j.1 p x j.2)
      (a:=speed a M.s ν) (U:=U) (R:=A.R)
      (fun j => s.bounds.physical h.metric s.radii j.1 j.2) J (k+2) hα
  · intro J k α hα
    exact Rated.holder_all
      (g:=fun j : Fin m × IX × IX =>
        fun w p i x => B.K c w i j.1 p x j.2.1 j.2.2 / (M.s w i)^2)
      (a:=target a M.s ν) (U:=U) (R:=A.R)
      (fun j => s.bounds.physical_mode h s.scalar s.radii v j.1 j.2.1 j.2.2) J k hα
  · intro C b k α hα
    exact Estimate.holder_all (F:=fun j : Index5 × Index5 => productEntry B c j.1 j.2)
      (d:=fun t : Observation U a C ι => t.rate M.s ν) (fun j => s.entries h v b j.1 j.2) k hα

end Marking
end Ricci5.Kummer.AxialGauge
