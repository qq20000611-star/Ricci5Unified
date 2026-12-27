import Ricci5.KummerCylinderStretch

/-! # Transport of the three estimates making up the parabolic norm -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {J : Type*} {q : I → Coeff J} {u : J → I → Field}

variable {p : Ultrafilter I} {Q : Coeff J} {L : J → Field}

variable (P : BasisChange)

def factor (α : ℝ) := 25 * stretch P^2 * stretch P^α

theorem factor_big (k : Fraction α) : 25 * stretch P^2 ≤ factor P α :=
  le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (one_stretch P) k.pos.le)

theorem factor_five (k : Fraction α) : 5 * stretch P ≤ factor P α :=
  le_trans (by nlinarith [one_stretch P]) (factor_big P k)

theorem factor_one (k : Fraction α) : 1 ≤ factor P α :=
  le_trans (by linarith [one_stretch P]) (factor_five P k)

variable (u₀ : 0 ≤ M) (k₀ : Fraction α) (a : ∀ y ∈ D, Smooth T F y)
    (b : Whole D (tower T F) 2 α M)

include u₀ k₀ a b

theorem sup_change (w : Word) (e : degree w ≤ 2) :
    Bdd (change P ⁻¹' D) (tower T (F ∘ change P) w) (factor P α*M) := by
  intro y d
  have h : change P y ∈ D := d
  have l : M ≤ factor P α*M := le_mul_of_one_le_left u₀ (factor_one P k₀)
  rcases e.eq_or_lt with r | r
  · rcases word_two r with rfl|⟨i,j,rfl⟩
    · exact (b.sup [none] (by decide) _ h).trans l
    change |ds i (ds j (F ∘ change P)) y| ≤ _
    rw [ds_twice_linear P (a _ h)]
    exact (linear_two P i j (u:=fun x v => ds x (ds v F) (change P y))
      (M:=M) (fun x v => b.sup [some x,some v] (by simp [cost]) _ h)).trans
      (mul_le_mul_of_nonneg_right (factor_big P k₀) u₀)
  rcases word_one (w:=w) (by omega) with rfl|⟨i,rfl⟩
  · exact (b.sup [] (by decide) _ h).trans l
  change |ds i (F ∘ change P) y| ≤ _
  rw [ds_linear P (F:=F) (z:=y) ((a _ h).space.differentiableAt (by simp))]
  apply (linear_sum P i (u:=fun j => ds j F (change P y)) (M:=M)
    (fun j => b.sup [some j] (by simp [cost]) _ h)).trans
  exact (by ring : 5*(M*stretch P) = 5*stretch P*M).trans_le
    (mul_le_mul_of_nonneg_right (factor_five P k₀) u₀)

theorem time_change (w : Word) (e : degree w + 1 = 2) :
    Tick (change P ⁻¹' D) (tower T (F ∘ change P) w) (1+α) (factor P α*M) := by
  rcases word_one (w:=w) (by omega) with rfl|⟨i,rfl⟩
  · simp at e
  intro x h y d r t s v
  have u : change P x ∈ D := h
  have g : change P y ∈ D := d
  have j : Near (change P x) (change P y) r := ⟨by simpa [change,v] using t.le,s.time⟩
  change |ds i (F ∘ change P) y - ds i (F ∘ change P) x| ≤ _
  rw [ds_linear P (F:=F) (z:=y) ((a _ g).space.differentiableAt (by simp)),
    ds_linear P (F:=F) (z:=x) ((a _ u).space.differentiableAt (by simp)),←Finset.sum_sub_distrib]
  simp only [←sub_mul]
  apply (linear_sum P i (u:=fun m => ds m F (change P y) - ds m F (change P x)) (M:=M*r^(1+α))
    (fun m => b.time [some m] (by simp [cost]) u g t j (congrArg P v))).trans
  calc
    _ = 5*stretch P * (M*r^(1+α)) := by ring
    _ ≤ factor P α * (M*r^(1+α)) := mul_le_mul_of_nonneg_right (factor_five P k₀) (by positivity)
    _ = _ := by ring

end Ricci5.Cylinder
