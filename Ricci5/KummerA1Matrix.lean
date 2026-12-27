import Ricci5.KummerA1Leibniz
import Ricci5.KummerA1Root
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Matrix fields, spatial and temporal derivatives, and uniform coercivity -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

abbrev MF (ι : Type) := ι → ι → Scalar
abbrev VF (ι : Type) := ι → Scalar

open scoped Matrix
variable {ι : Type} {G H P Q A : MF ι} {D D' : Set Y} {k : ℕ} {a : ℝ} {z y : Y}

def mat (G : MF ι) (z : Y) : Matrix ι ι ℝ := Matrix.of (fun i j => G i j z)
def matrixField (f : Y → Matrix ι ι ℝ) : MF ι := fun i j z => f z i j
def trp (G : MF ι) : MF ι := fun i j => G j i
def MD (i : Dir) (G : MF ι) : MF ι := fun j k => pd i (G j k)
abbrev MX (i : Ix) (G : MF ι) := MD (some i) G
abbrev MT (G : MF ι) := MD none G

def SM (D : Set Y) (G : MF ι) := ∀ i j, Smooth D (G i j)
def RM (D : Set Y) (a : ℝ) (k : ℕ) (G : MF ι) := ∀ i j, Reg D a k (G i j)
def Sym (D : Set Y) (G : MF ι) := ∀ z ∈ D, ∀ i j, G i j z = G j i z

theorem SM.partial (s : SM D G) (i : Dir) : SM D (MD i G) := fun j l => (s j l).partial i
theorem RM.smooth (s : RM D a k G) : SM D G := fun i j => (s i j).smooth
theorem RM.lower {n : ℕ} (s : RM D a k G) (c : n ≤ k) : RM D a n G :=
  fun i j => (s i j).lower c
theorem RM.restrict (s : RM D a k G) (c : D' ⊆ D) : RM D' a k G :=
  fun i j => (s i j).restrict c
theorem RM.dx (s : RM D a (k+1) G) (i : Ix) : RM D a k (MX i G) :=
  fun j l => (s j l).dx i
theorem RM.dt (s : RM D a (k+2) G) : RM D a k (MT G) := fun i j => (s i j).dt
theorem RM.tr (s : RM D a k G) : RM D a k (trp G) := fun i j => s j i

@[simp] theorem mat_field (f : Y → Matrix ι ι ℝ) (z : Y) : mat (matrixField f) z = f z := rfl
@[simp] theorem mat_apply (G : MF ι) (z : Y) (i j : ι) : mat G z i j = G i j z := rfl
@[simp] theorem mat_tr (G : MF ι) (z : Y) : mat (trp G) z = (mat G z)ᵀ := rfl
@[simp] theorem mat_Dtr (G : MF ι) (i : Dir) (z : Y) :
    mat (MD i (trp G)) z = (mat (MD i G) z)ᵀ := rfl
theorem Sym.tr (h : Sym D G) (p : z ∈ D) : (mat G z)ᵀ = mat G z :=
  Matrix.ext fun i j => h z p j i
theorem Sym.restrict (s : Sym D G) (c : D' ⊆ D) : Sym D' G :=
  fun _ p => s _ (c p)

end Ricci5.Kummer.AxisChart
