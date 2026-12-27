import Ricci5.KummerParametrixLow

/-! # Small factors for the derivative errors in a short time slab -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

structure Window (T α δ : ℝ) : Prop where
  frac : Fraction α
  pos : 0 < δ
  one : δ ≤ 1
  short : T ≤ δ^2

namespace Window
variable (h : Window T α δ)
include h

theorem close : T ≤ 1^2 := h.short.trans (pow_le_pow_left₀ h.pos.le h.one _)

theorem base (x : z ∈ slab T) : (0,z.2) ∈ slab T ∧ Near (0,z.2) z δ := by
  refine ⟨⟨le_refl _,x.1.trans x.2⟩,by simpa using h.pos.le,?_⟩
  simpa only [sub_zero,abs_of_nonneg x.1] using x.2.trans h.short

theorem top (p : Par T V 2 α M) (g : Initial V)
    (e : degree w = 2) (k : w ≠ dt) : Bdd (slab T) (V w) (M*δ^α) := by
  intro z x
  obtain ⟨a,c⟩ := h.base x
  have b := p.estimates.top w e a x h.pos c
  rw [spatial_zero p.jets (x.1.trans x.2) g e.le k,sub_zero] at b
  exact b

theorem low (n : 0 ≤ M) (p : Par T V 2 α M) (g : Initial V)
    (l : degree w ≤ 1) : Bdd (slab T) (V w) (M*δ) := by
  intro z x
  obtain ⟨a,c⟩ := h.base x
  have b := low_time p h.frac n l a x ⟨h.pos,h.one⟩ c rfl
  rw [spatial_zero p.jets (x.1.trans x.2) g (by omega)
    (by intro e; rw [e,degree_dt] at l; omega),sub_zero] at b
  exact b

theorem lower_osc (n : 0 ≤ M) (p : Par T V 2 α M) (g : Initial V)
    (l : degree w ≤ 1) : Osc (slab T) (V w) α (6*M*δ^(1-α)) := by
  intro z x y q r a v
  have k : 0 < 1-α := sub_pos.mpr h.frac.lt
  rcases le_total r δ with i|i
  · apply (low_near p h.frac n l x q ⟨a,i.trans h.one⟩ v).trans
    calc
      _ = 6*M*r^(1-α)*r^α := by
        rw [mul_assoc,←Real.rpow_add a,sub_add_cancel,Real.rpow_one,mul_assoc]
      _ ≤ _ := by gcongr
  have b := h.low n p g l
  refine (abs_sub _ _).trans ((add_le_add (b y q) (b z x)).trans ?_)
  have m := h.pos
  calc
    _ ≤ 6*M*δ^(1-α)*δ^α := by
      rw [mul_assoc,←Real.rpow_add m,sub_add_cancel,Real.rpow_one]
      nlinarith
    _ ≤ _ := by have := h.frac.pos; gcongr

end Window

end Ricci5.Parametrix
