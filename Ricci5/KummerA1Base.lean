import Ricci5.KummerA2Jets

/-! # Uniform scalar norms on open preterminal sets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

abbrev Scalar := Y → ℝ

/-- Pointwise smoothness on the working open set. There is no smoothness
requirement at the missing terminal time. -/
def Smooth (D : Set Y) (F : Scalar) := ∀ z ∈ D, ContDiffAt ℝ ∞ F z

class OpenD (D : Set Y) : Prop where
  isOpen : IsOpen D

instance : OpenD univ := ⟨isOpen_univ⟩

def B (D : Set Y) (F : Scalar) := ∃ C, 0 < C ∧ Bdd D F C
def H (D : Set Y) (a : ℝ) (F : Scalar) := ∃ C, 0 < C ∧ Osc D F a C
def Kt (D : Set Y) (a : ℝ) (F : Scalar) := ∃ C, 0 < C ∧ Tick D F (1+a) C

structure C0 (D : Set Y) (a : ℝ) (F : Scalar) : Prop where
  b : B D F
  h : H D a F

/-- A rectangular jet norm. The lower Hölder bounds follow on a cylinder
from the usual norm containing only the top two seminorms. -/
structure Reg (D : Set Y) (a : ℝ) (k : ℕ) (F : Scalar) : Prop where
  smooth : Smooth D F
  base : ∀ w, degree w ≤ k → C0 D a (jet F w)
  clock : ∀ w, degree w < k → Kt D a (jet F w)

variable {D D' : Set Y} {a p : ℝ} {F G : Scalar} {k n : ℕ} {i : Dir} {w : Word}

theorem domain_open (D : Set Y) [OpenD D] : IsOpen D := OpenD.isOpen

theorem B.of_bound {C : ℝ} (p : Bdd D F C) : B D F :=
  ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),p.mono (le_max_right _ _)⟩
theorem H.of_bound {C : ℝ} (p : Osc D F a C) : H D a F :=
  ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),p.mono (le_max_right _ _)⟩
theorem Kt.of_bound {C : ℝ} (p : Tick D F (1+a) C) : Kt D a F :=
  ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),p.mono (le_max_right _ _)⟩

theorem Reg.c (h : Reg D a k F) : C0 D a F := h.base [] (Nat.zero_le _)
theorem Reg.b (h : Reg D a k F) : B D F := h.c.b
theorem Reg.h (h : Reg D a k F) : H D a F := h.c.h
theorem Reg.tick (h : Reg D a k F) (p : 0 < k) : Kt D a F := h.clock [] p

theorem Reg.lower (h : Reg D a k F) (p : n ≤ k) : Reg D a n F :=
  ⟨h.smooth,fun w j => h.base w (j.trans p),fun w j => h.clock w (j.trans_le p)⟩

end Ricci5.Kummer.AxisChart
