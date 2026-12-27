import Ricci5.KummerB2Mixed
import Ricci5.KummerB2Atlas

/-! # Parameter-independent covector coordinates in a fixed smooth marking -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

structure Marking (A : Atlas Λ ι V) (Ω : Type*) (m : ℕ) where
  idx : Ω → Param m → Λ
  s : Ω → ι → ℝ
  read : Ω → ι → V →ₗ[ℝ] (X → X)
  scale : ∀ w p i, A.s (idx w p) i = s w i
  fixed : ∀ w p i, A.read (idx w p) i = read w i

namespace Marking
variable (M : Marking A Ω m)

def W (δ : ℝ) (w : Ω) (i : ι) := M.s w i ^ δ • M.read w i
def G (w : Ω) (p : Param m) := A.G (M.idx w p)
def L (w : Ω) (p : Param m) := A.op (M.idx w p)
def c (j : IX) (s : Slot) : Field Ω m ι := fun w p i x => rowCoef (M.G w p i) x j s

def field (δ : ℝ) (u : Ω → Param m → V) (j : IX) : Field Ω m ι :=
  fun w p i x => M.W δ w i (u w p) x j
def image (u : Ω → Param m → V) (w : Ω) (p : Param m) := M.L w p (u w p)
def term (ν : ℝ) (u : Ω → Param m → V) (j : IX) (s : Slot) :=
  spatial (M.field ν u (Slot.entry j s)) (Slot.indices s)
def load (ν : ℝ) (u : Ω → Param m → V) (j : IX) := M.field (ν+2) (M.image u) j
def Coefficients (U : Region Ω m) := ∀ j s, Mixed U A.R (M.c j s)
def SmoothMetric (U : Region Ω m) :=
  (∀ j k, Mixed U A.R (fun w p i x => M.G w p i x j k)) ∧
  (∀ j k, Mixed U A.R (fun w p i x => (M.G w p i x)⁻¹ j k))
def Inside (U : Region Ω m) (S : Set Λ) := ∀ w p, p ∈ U.dom w → M.idx w p ∈ S

theorem radius (w i) : 0 < M.s w i := M.scale w 0 i ▸ A.radius (M.idx w 0) i
theorem weighted (δ w p i) : A.W δ (M.idx w p) i = M.W δ w i := by
  rw [Atlas.W,M.fixed,M.scale]; rfl

theorem rows (ν w p i v x) (hx : x ∈ ball (0:X) A.R) (j) :
    M.W (ν+2) w i (M.L w p v) x j =
      ∑ s, M.c j s w p i x * pick (M.W ν w i v) j s x := by
  let τ : Unit → Λ := fun _ => M.idx w p
  let b : Unit → V := fun _ => v
  have e := (A.equation ν τ b).row_eq (A.charts τ) (A.regular ν τ b) ((),i) hx j
  change row (rowCoef (M.G w p i)) (A.W ν (M.idx w p) i v) x j =
    A.W (ν+2) (M.idx w p) i (M.L w p v) x j at e
  rw [M.weighted,M.weighted] at e
  exact e.symm

variable {M}
theorem SmoothMetric.gamma (a : M.SmoothMetric U) (l i j) :
    Mixed U A.R (fun w p t x => christoffel (M.G w p t) x l i j) :=
  Mixed.scale (Mixed.sum fun k => (a.2 l k).mul
    ((((a.1 j k).part i).add ((a.1 i k).part j)).sub ((a.1 i j).part k))) _

theorem SmoothMetric.coefficients (a : M.SmoothMetric U) : M.Coefficients U := by
  intro j s
  rcases s with ⟨i,k,_|⟨l,b|⟨d,t⟩⟩⟩
  · exact a.2 i k
  · unfold c
    simp only [rowCoef]
    split_ifs
    · exact ((a.2 i k).mul ((a.gamma l k j).part i)).neg
    · exact ((a.2 i k).mul (a.gamma l k j)).neg
    · exact ((a.2 i k).mul (a.gamma l i k)).neg
    · exact ((a.2 i k).mul (a.gamma l i j)).neg
  · cases d
    · exact (a.2 i k).mul ((a.gamma l i j).mul (a.gamma t k l))
    · exact (a.2 i k).mul ((a.gamma l i k).mul (a.gamma t l j))

end Marking
end Ricci5.Kummer.AxialGauge
