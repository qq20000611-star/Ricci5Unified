import Ricci5.KummerA3Freezing

/-! # Scale freezing from the logarithmic derivative bounds of A3 -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace Scales
open LogScale
variable {D : ℕ → Type*} {s : Scales D} {C : ℝ}
variable {ι : Type*} {l : Filter ι} {m : ι → ℕ} {x y : ∀ i, D (m i)}

/-- Includes paths through a clipped initial face. The parameter C
    incorporates the size of the chosen compact window. -/
def Connects (s : Scales D) (f : ∀ n, D n → ℝ) (C : ℝ) (n : ℕ) (x y : D n) : Prop :=
  ∃ γ : ℝ → D n, γ 0 = x ∧ γ 1 = y ∧
    Path (s.L n ∘ γ) (s.L n ∘ γ) C (s.R n x) ∧
    Path (s.L n ∘ γ) (f n ∘ γ) C (s.R n x)

theorem Connects.length {f : ∀ n, D n → ℝ} {n} {u v : D n}
    (h : s.Connects f C n u v) : s.Connects s.L C n u v := by
  obtain ⟨γ,h₀,h₁,g,_⟩ := h
  exact ⟨γ,h₀,h₁,g,g⟩

theorem variation {f : ∀ n, D n → ℝ} {n} {u v : D n} (hc : 0 ≤ C)
    (h : s.Connects f C n u v) (small : rate C (2*s.slow n) < Real.log 2) :
    |Real.log (f n v / f n u)| ≤ rate C (2*s.slow n) := by
  obtain ⟨γ,rfl,rfl,g,t⟩ := h
  exact g.change t hc (s.radii n _).2.2.1.le (s.short n _) small

theorem frozen (f : ∀ n, D n → ℝ) (hc : 0 ≤ C) (hm : Tendsto m l atTop)
    (h : ∀ᶠ i in l, s.Connects f C (m i) (x i) (y i)) :
    Tendsto (fun i => f (m i) (y i) / f (m i) (x i)) l (𝓝 1) := by
  have v : ∀ i, ∃ γ : ℝ → D (m i), s.Connects f C (m i) (x i) (y i) →
      γ 0 = x i ∧ γ 1 = y i ∧
      Path (s.L (m i) ∘ γ) (s.L (m i) ∘ γ) C (s.R (m i) (x i)) ∧
      Path (s.L (m i) ∘ γ) (f (m i) ∘ γ) C (s.R (m i) (x i)) := by
    intro i
    by_cases hi : s.Connects f C (m i) (x i) (y i)
    · obtain ⟨γ,g⟩ := hi
      exact ⟨γ,fun _ => g⟩
    · exact ⟨fun _ => x i,fun e => False.elim (hi e)⟩
  choose γ g using v
  have t := Path.ratio (β:=fun i => s.R (m i) (x i)) (L:=fun i => s.L (m i) ∘ γ i)
    (f:=fun i => f (m i) ∘ γ i) hc (s.freezes.comp hm) (by
      filter_upwards [h] with i hi
      obtain ⟨a,_,p,q⟩ := g i hi
      refine ⟨(s.radii _ _).2.2.1.le,?_,p,q⟩
      simpa only [Function.comp_apply,a] using! s.short (m i) (x i))
  refine t.congr' (h.mono fun i hi => ?_)
  simp only [Function.comp_apply,(g i hi).1,(g i hi).2.1]

theorem frozen_A (hc : 0 ≤ C) (hm : Tendsto m l atTop)
    (h : ∀ᶠ i in l, s.Connects s.a C (m i) (x i) (y i)) :
    Tendsto (fun i => s.A (m i) (y i) / s.A (m i) (x i)) l (𝓝 1) :=
  amplitude s.p (fun i => s.pos _ (x i)) (fun i => s.pos _ (y i))
    (frozen _ hc hm h) (frozen _ hc hm (h.mono fun _ e => e.length))

end Scales

end Ricci5.Kummer.MovingCap
