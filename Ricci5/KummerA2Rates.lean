import Ricci5.KummerA2Synthesis
import Ricci5.KummerA2Pairs

/-! # Rates on spatial subsets and differences of single packets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def RateOn (S : Set E) (u : Family) (w : Word) (p C : ℝ) :=
  ∀ b, 0 < b → ∀ z : Y, z.2 ∈ S → |u b w z| ≤ C * b^p

variable {B p C h b : ℝ} {S : Set E} {u : Family} {w : Word} {z y : Y}

theorem Rate.onSet (e : Rate u w p C) (S : Set E) : RateOn S u w p C :=
  fun b d z _ => e b d z
theorem RateOn.global (e : RateOn univ u w p C) : Rate u w p C :=
  fun b d z => e b d z trivial

theorem RateOn.pair (e : RateOn S u w p C) (d : 0 < b) (x₀ : z.2 ∈ S) (x₁ : y.2 ∈ S) :
    |u b w y - u b w z| ≤ 2 * C * b^p := by
  apply (abs_sub _ _).trans
  linarith [e b d z x₀,e b d y x₁]

theorem time_rate (c : 0 ≤ C) (a : Coherent u) (t : RateOn S u (none::w) (p-2) C)
    (x : z.2 ∈ S) (j : Near z y h) (e : y.2 = z.2) (d : 0 < b) :
    |u b w y - u b w z| ≤ C * b^(p-2) * h^2 := by
  exact time_mean (a b d w none) (by positivity) j.time e (fun r => t _ d _ x)

theorem traded (d : 0 < b) (r : 0 < h) (j : h ≤ b) (p : ℝ) :
    b^(p-2) * h^2 ≤ b^(p-1) * h := by
  rw [Real.rpow_sub d,Real.rpow_sub d,Real.rpow_one,Real.rpow_two]
  field_simp
  exact j

theorem space_time_rate (c : 0 ≤ C) (a : Coherent u)
    (l : ∀ i, RateOn S u (some i::w) (p-1) C) (t : RateOn S u (none::w) (p-2) C)
    (x : ∀ v, ‖v-z.2‖ ≤ 6*h → v ∈ S) (j : Near z y h) (r : 0 < h) (d : h < b) :
    |u b w y - u b w z| ≤ 6*C * (h^(1:ℝ) * b^(p-1)) := by
  have g := r.trans d
  have v := space_mean (D:=fun i => u b (some i::w)) (t:=y.1)
    (fun i => (a b g w (some i)).spatial _) (C:=C*b^(p-1)) (by positivity) j.space
    (fun i v e => l i _ g _ (x _ e))
  have k := time_rate (y:=(y.1,z.2)) c a t (x _ (by simp; positivity))
    ⟨by simpa using r.le,j.time⟩ rfl g
  apply (abs_sub_le _ (u b w (y.1,z.2)) _).trans
  have e := mul_le_mul_of_nonneg_left (traded g r d.le p) c
  rw [Real.rpow_one]
  rw [Prod.mk.eta] at v
  linarith

end Ricci5.Kummer.AxisHeat
