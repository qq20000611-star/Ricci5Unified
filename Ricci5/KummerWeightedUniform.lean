import Ricci5.KummerWeightedNormalize

/-! # Uniform inverse estimates by exclusion of normalized limits -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Weighted

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {J S A : Type} {p : Ultrafilter I} {b : Bool}
open AtlasHeat

variable {H₀ : Type} {a : A} {v : H₀} (B₀ : Family A H₀ J S α)

namespace Family

def Small (δ : ℝ) := ∀ a, |B₀.size a| ≤ δ → ∀ v M, 0 ≤ M → M ≤ δ →
  B₀.solution a v M → (B₀.test a v).Pass α 1

structure Sequence (B₀ : Family A H₀ J S α) (p : Ultrafilter ℕ) where
  index : ℕ → A
  field : ℕ → H₀
  error : ℕ → ℝ
  approach : Tendsto (fun n => B₀.size (index n)) p (𝓝 0)
  decay : Tendsto error p (𝓝 0)
  nn : ∀ n, 0 ≤ error n
  equation : ∀ n, B₀.solution (index n) (field n) (error n)
  estimate : ∀ n, (B₀.test (index n) (field n)).Pass α 1

def Sequence.tests {B₀ : Family A H₀ J S α} {p : Ultrafilter ℕ} (w : B₀.Sequence p) :=
  fun n => B₀.test (w.index n) (w.field n)

def Rigidity [Fintype J] := ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
  ∀ w : B₀.Sequence p, Test.Vanishes p α w.tests

theorem small [Fintype J] (k : Fraction α) (g : B₀.Rigidity) : ∃ δ > 0, B₀.Small δ := by
  classical
  by_contra! fail
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pick (n : ℕ) : ∃ a x M, |B₀.size a| ≤ e n ∧ 0 ≤ M ∧ M ≤ e n ∧
      B₀.solution a x M ∧ (B₀.test a x).Pass α 1 ∧ ¬(B₀.test a x).Pass α (1/2) := by
    have b := fail (e n) (by unfold e; positivity)
    unfold Small at b
    push Not at b
    obtain ⟨a,d,v,M,u,w,q,r⟩ := b
    obtain ⟨x,N,p,h,s,t⟩ := B₀.normalize q u r
    exact ⟨a,x,N,d,p,h.trans w,s,t⟩
  choose a x M d u w q r j using pick
  have t : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have m : Tendsto (fun n => B₀.size (a n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (Real.norm_eq_abs _).trans_le (d n)) t
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have i : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let y : B₀.Sequence p := ⟨a,x,M,m.mono_left i,(squeeze_zero u w t).mono_left i,u,q,r⟩
  obtain ⟨n,b⟩ := ((g p i y).small k (by norm_num : (0:ℝ) < 1/2)).exists
  exact j n b

end Family

end Ricci5.Weighted
