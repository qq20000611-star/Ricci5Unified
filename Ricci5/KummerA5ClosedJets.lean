import Ricci5.KummerA5Complete
import Ricci5.KummerA5Lines

/-! # Uniform limits of compatible jets, including both faces of the time strip -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

theorem limit_derivative {s : Set ℝ} (hs : Convex ℝ s)
    {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (d : ∀ n, ∀ x ∈ s, HasDerivWithinAt (F n) (G n x) s x)
    (a : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ s, |G n x - g x| ≤ ε)
    {x : ℝ} (hx : x ∈ s) : HasDerivWithinAt f (g x) s x := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε h
  have l := show 0 < ε/5 by positivity
  obtain ⟨n,t⟩ := (b _ l).exists
  have k := Metric.tendsto_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp (d n x hx)) _ l
  filter_upwards [k,self_mem_nhdsWithin] with y q m
  have j : y ≠ x := m.2
  have r : |(f y-F n y)-(f x-F n x)| ≤ (ε/5+ε/5) * |y-x| := by
    apply le_of_tendsto (((a y m.1).sub_const (F n y)).sub
      ((a x hx).sub_const (F n x))).abs
    filter_upwards [b _ l] with i e
    have v := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun z => F i z - F n z) (f':=fun z => G i z - G n z)
      (fun z w => (d i z w).sub (d n z w))
      (C:=ε/5+ε/5) (fun z w => by
        rw [Real.norm_eq_abs]
        exact (abs_sub_le _ (g z) _).trans (add_le_add (e z w)
          ((abs_sub_comm _ _).trans_le (t z w)))) hx m.1
    simpa only [Real.norm_eq_abs] using! v
  have r' : |slope f x y - slope (F n) x y| ≤ ε/5+ε/5 := by
    rw [slope_def_field,slope_def_field,←sub_div,abs_div,sub_sub_sub_comm]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr j))).mpr r
  rw [Real.dist_eq] at q ⊢
  apply (abs_sub_le _ (slope (F n) x y) _).trans_lt
  linarith only [r',abs_sub_le (slope (F n) x y) (G n x) (g x),q,t x hx,h]

theorem closed_jets {p : Params} {u : ℕ → Jet} {v : Jet} (d : ∀ n, Classical p (u n))
    (a : Converges u v) (b : Uniform u v) : Classical p v := by
  have space {i j : Slot}
      (h : ∀ n, ∀ t ∈ p.I, ∀ x, HasDerivAt (fun z => u n i (t,z)) (u n j (t,x)) x)
      (t : ℝ) (l : t ∈ p.I) (x : ℝ) :
      HasDerivAt (fun z => v i (t,z)) (v j (t,x)) x := by
    apply hasDerivWithinAt_univ.mp
    exact limit_derivative (F:=fun n z => u n i (t,z)) (G:=fun n z => u n j (t,z))
      (g:=fun z => v j (t,z)) convex_univ
      (fun n z _ => (h n t l z).hasDerivWithinAt) (fun z _ => a i (t,z))
      (fun ε r => (b ε r).mono fun n e z _ => e j (t,z)) (mem_univ x)
  refine ⟨space (fun n => (d n).space),space (fun n => (d n).second),?_⟩
  intro x t l
  exact limit_derivative (F:=fun n s => u n .v (s,x)) (G:=fun n s => u n .t (s,x))
    (g:=fun s => v .t (s,x)) (convex_Icc _ _) (fun n => (d n).time x)
    (fun s _ => a .v (s,x)) (fun ε r => (b ε r).mono fun n e s _ => e .t (s,x)) l

end Ricci5.Kummer.Terminal
