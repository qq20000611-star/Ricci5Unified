import Ricci5.KummerB3Multiplier

/-! # Compact parameters for a moving metric in local frames -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator


abbrev Box := ↥(Icc (fun _ _ : I => (-1:ℝ)) (fun _ _ : I => (1:ℝ)))

def unitEntries (A : Mat) : Box := by
  refine ⟨fun i j => A i j / magnitude A,?_,?_⟩
  · intro i j
    rcases (magnitude_nn A).eq_or_lt with h|h
    · change -1 ≤ A i j / magnitude A
      rw [← h,div_zero]
      norm_num
    exact (le_div_iff₀ h).mpr (by rw [neg_one_mul]; exact (abs_le.mp (magnitude_le A i j)).1)
  · intro i j
    rcases (magnitude_nn A).eq_or_lt with h|h
    · change A i j / magnitude A ≤ 1
      rw [← h,div_zero]
      norm_num
    exact (div_le_iff₀ h).mpr (by rw [one_mul]; exact (abs_le.mp (magnitude_le A i j)).2)

theorem unit_entries (A : Mat) : A = magnitude A • Matrix.of (unitEntries A).val := by
  ext i j
  change A i j = magnitude A * (A i j / magnitude A)
  rcases eq_or_ne (magnitude A) 0 with h|h
  · rw [h,zero_mul]
    exact abs_nonpos_iff.mp ((magnitude_le A i j).trans h.le)
  exact (mul_div_cancel₀ _ h).symm

namespace FrameRate
variable {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y] {t : ℝ}
  {f g : ℝ → K → ℝ} {A B : ℝ → K → Mat}

structure Rate (t : ℝ) (f : ℝ → K → ℝ) : Prop where
  cont : ∀ y, ContinuousAt (Function.uncurry f) (t,y)
  rate : CompactRate f t

def Entries (t : ℝ) (A : ℝ → K → Mat) :=
  ∀ i j, Rate t (fun s y => A s y i j)

theorem Rate.prod (a : Rate t f) (b : Rate t g) :
    Rate t (fun s y => f s y * g s y) :=
  ⟨fun y => (a.cont y).mul (b.cont y),a.rate.mul b.rate a.cont b.cont⟩

theorem Rate.add (a : Rate t f) (b : Rate t g) :
    Rate t (fun s y => f s y + g s y) := by
  obtain ⟨u,r,h⟩ := a.rate
  obtain ⟨v,s,k⟩ := b.rate
  exact ⟨fun y => (a.cont y).add (b.cont y),fun z y => u z y+v z y,
    (r.and s).mono fun _ p y => (p.1 y).add (p.2 y),fun y => (h y).add (k y)⟩

theorem Rate.comp (a : Rate t f) {p : Y → K} (b : Continuous p) :
    Rate t (fun s y => f s (p y)) := by
  have u : Continuous (fun z : ℝ × Y => (z.1,p z.2)) := continuous_fst.prodMk (b.comp continuous_snd)
  obtain ⟨v,s,k⟩ := a.rate
  exact ⟨fun y => (a.cont (p y)).comp (g:=Function.uncurry f) (f:=fun z : ℝ × Y => (z.1,p z.2)) (u.continuousAt (x:=(t,y))),fun z y => v z (p y),
    s.mono fun _ r y => r (p y),fun y => (k (p y)).comp (g:=Function.uncurry v) (f:=fun z : ℝ × Y => (z.1,p z.2)) (u.continuousAt (x:=(t,y)))⟩

theorem Rate.const {v : K → ℝ} (h : Continuous v) : Rate t (fun _ y => v y) :=
  ⟨fun _ => (h.comp continuous_snd).continuousAt,fun _ _ => 0,
    .of_forall fun s y => hasDerivAt_const s (v y),fun _ => continuousAt_const⟩

theorem Entries.mul (a : Entries t A) (b : Entries t B) :
    Entries t (fun s y => A s y * B s y) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_four]
  exact ((((a i 0).prod (b 0 j)).add ((a i 1).prod (b 1 j))).add
    ((a i 2).prod (b 2 j))).add ((a i 3).prod (b 3 j))

theorem Entries.action (a : Entries t A) (b : Entries t B) :
    Entries t (fun s y => action (A s y) (B s y)) := by
  have c : Entries t (fun s y => (A s y)ᵀ) := fun i j => a j i
  exact fun i j => (a.mul b i j).add (b.mul c i j)

theorem Entries.change (a : Entries t A) (r : Rate t f) (b : Entries t B) :
    Entries t (fun s y => change (A s y) (f s y) (B s y)) :=
  fun i j => r.prod ((a.mul b).mul a i j)

end FrameRate

end Ricci5.Kummer.Projection.Tensor

