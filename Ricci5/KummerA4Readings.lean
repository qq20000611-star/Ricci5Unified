import Ricci5.KummerA4Uniform

/-! # Euclidean derivative bounds and all scaled Hölder readings from the full norm -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {W : Phase} {D : Set Point} {u : Point} {q r M : ℝ}

def slotMag (W : Phase) (j : Slot) (u : Point) := mag (fun i _ => W i j) u

structure Readings (p : Params) (W : Phase) (D : Set Point) (q r M : ℝ) : Prop where
  full : ∀ i, Full D (W i) p.α q r M
  holder : ∀ i j, Source D (W i j) p.α (q-deg j) r (2*M)
  firstTime : ∀ i, Tick D (W i .z) p.α (M * r^(q-2-p.α))

theorem readings (s : Rect p D) (d : 0 < r) (n : 0 ≤ M)
    (i : ∀ j, Classical p (W j)) (h : ∀ j, Full D (W j) p.α q r M) :
    Readings p W D q r M := by
  refine ⟨h,fun j l => ?_,fun j => (h j).tick⟩
  cases l with
  | v => simpa only [deg,sub_zero] using (h j).value d n s (i j)
  | z => exact (h j).first d n s (i j)
  | zz => exact (h j).second.mono d (by linarith)
  | t => exact (h j).time.mono d (by linarith)

theorem Readings.mag (h : Readings p W D q r M) (a : u ∈ D) :
    Terminal.mag W u ≤ 2*M*r^q := by
  rw [mul_assoc]
  exact mag_upper _ _ fun i => by simpa only [deg,sub_zero] using (h.full i).sup .v u a

theorem Readings.gradient (h : Readings p W D q r M) (a : u ∈ D) :
    slotMag W .z u ≤ 2*M*r^(q-1) := by
  rw [mul_assoc]
  exact mag_upper _ _ fun i => (h.full i).sup .z u a

theorem Readings.second (h : Readings p W D q r M) (a : u ∈ D) :
    slotMag W .zz u + slotMag W .t u ≤ 4*M*r^(q-2) := by
  rw [mul_assoc,show (4:ℝ) = 2+2 by norm_num,add_mul]
  exact add_le_add (mag_upper _ _ fun i => (h.full i).sup .zz u a)
    (mag_upper _ _ fun i => (h.full i).sup .t u a)

theorem Readings.nat (h : Readings p W D p.n r M) (a : u ∈ D) :
    Terminal.mag W u ≤ 2*M*r^p.n ∧
    slotMag W .z u ≤ 2*M*r^(p.n-1) ∧
    slotMag W .zz u + slotMag W .t u ≤ 4*M*r^(p.n-2) := by
  have i : 2 ≤ p.n := le_trans (by decide) p.n_ge
  simpa only [←Real.rpow_natCast, Nat.cast_sub i, Nat.cast_sub (show 1 ≤ p.n by omega),
    Nat.cast_one,Nat.cast_ofNat] using And.intro (h.mag a) (And.intro (h.gradient a) (h.second a))

theorem Readings.zero (h : Readings p W D 0 r M) (a : u ∈ D) (i : 0 < r) :
    slotMag W .z u ≤ 2*M/r ∧ slotMag W .zz u + slotMag W .t u ≤ 4*M/r^2 := by
  simpa only [zero_sub,Real.rpow_neg i.le,Real.rpow_one,Real.rpow_two,div_eq_mul_inv]
    using And.intro (h.gradient a) (h.second a)

end Ricci5.Kummer.Terminal
