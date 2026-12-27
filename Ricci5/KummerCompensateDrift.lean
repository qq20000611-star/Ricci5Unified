import Ricci5.KummerCompensatePhase

/-! # Reduced drift of a phase-dependent frame -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Compensate

open Kummer.AxisHeat Parametrix AtlasHeat Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {I : Type*} [Fintype I] {A ξ : I → Field}

variable {b : Ix → Field} {Z : I → Ix → Field}

def advect (b : Ix → Field) (F : Field) : Field :=
  fun y => ∑ j, b j y * ds j F y

def along (Z : I → Ix → Field) (F : Field) (d : I) : Field := advect (Z d) F

def horizontal (i : Ix) (Z : I → Ix → Field) (ξ : I → Field) (F : Field) : Field :=
  liftD i (along Z F) ξ F

def rawDrift (T : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field) (ξ : I → Field)
    (j : Ix) : Field :=
  fun y => b j y - ∑ d, Z d j y * q.principal T (ξ d) y

theorem advection_shift (T : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (F : Field) (y : Y) :
    advect (rawDrift T q b Z ξ) F y =
      advect b F y - ∑ d, along Z F d y * q.principal T (ξ d) y := by
  simp only [rawDrift,along,advect,sub_mul,Finset.sum_mul,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => by ring

structure PhaseFrame (T α : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (y : Y) : Prop where
  elliptic : System T α q y
  phase : ∀ d, Second T α (ξ d) y
  drift : ∀ j, First T α (b j) y
  vector : ∀ d j, Second T α (Z d j) y

def Heat (T α : ℝ) (q : Coeff J) (b : Ix → Field) (Z : I → Ix → Field)
    (ξ : I → Field) (F : Field) (y : Y) :=
  Second T α F y ∧ q.principal T F y = advect (rawDrift T q b Z ξ) F y

theorem advect_first (u : ∀ j, First T α (b j) z) (f : Second T α F z) :
    First T α (advect b F) z :=
  First.total fun j => (u j).mul (f.space j)

theorem PhaseFrame.shift (a : PhaseFrame T α q b Z ξ z) (f : Heat T α q b Z ξ F z) :
    ShiftedEquation T α q (along Z F) ξ F (advect b F) z := by
  refine ⟨a.elliptic,f.1,a.phase,
    fun d => advect_first (fun j => (a.vector d j).value) f.1,advect_first a.drift f.1,?_⟩
  exact eq_sub_iff_add_eq.mp (f.2.trans (advection_shift T q b Z ξ F z))

theorem PhaseFrame.local_drift (a : PhaseFrame T α q b Z ξ z) (i : Ix) :
    Local T α (rawDrift T q b Z ξ i) z :=
  (a.drift i).zero.sub (Local.total fun d => (a.vector d i).value.zero.mul
    (principal_local a.elliptic.elliptic (a.phase d)))

end Ricci5.Compensate
