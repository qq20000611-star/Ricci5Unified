import Ricci5.KummerA3Directional
import Ricci5.KummerA3WindowFreezing

/-! # Using a local lift of an axial periodic scale -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace Scales
open LogScale
variable {D : ℕ → Type*} {s : Scales D} {C : ℝ}
variable {ι : Type*} {l : Filter ι} {m : ι → ℕ} {x y : ∀ i, D (m i)}

/-- The same segment can be used for a, both radii and the coefficient c.
    A map into the axial parameters need only lift the material segment
    under consideration. -/
theorem Connects.of_derivatives {n : ℕ} (F : ∀ n, D n → ℝ)
    (φ : ℝ × ℝ → D n) (u v : ℝ × ℝ) {H : ℝ}
    (hz : |v.1| ≤ H*s.R n (φ u)) (ht : |v.2| ≤ H*s.R n (φ u)^2)
    (pos : ∀ z, 0 < F n z)
    (length : ContinuousOn ((s.L n ∘ φ) ∘ segment u v) (Icc 0 1))
    (field : ContinuousOn ((F n ∘ φ) ∘ segment u v) (Icc 0 1))
    (d : ∀ t ∈ Ioo (0:ℝ) 1, Derivatives (s.L n ∘ φ) (s.L n ∘ φ) C (segment u v t))
    (g : ∀ t ∈ Ioo (0:ℝ) 1, Derivatives (s.L n ∘ φ) (F n ∘ φ) C (segment u v t)) :
    s.Connects F (C*H) n (φ u) (φ (u+v)) := by
  refine ⟨φ ∘ segment u v,by simp [LogScale.segment],by simp [LogScale.segment],?_,?_⟩
  · exact direction hz ht (fun t _ => (s.radii _ _).2.2.2) length d
  exact direction hz ht (fun t _ => pos _) field g

theorem flat_inner {b : ι → ℝ}
    (h : Tendsto (fun i => b i / s.a (m i) (x i)) l atTop) :
    Tendsto (fun i => s.a (m i) (x i) / b i) l (𝓝 0) := by
  exact h.inv_tendsto_atTop.congr fun _ => inv_div _ _

theorem flat_outer (s : Scales D) (hm : Tendsto m l atTop) (x : ∀ i, D (m i)) :
    Tendsto (fun i => s.a (m i) (x i) / s.R (m i) (x i)) l (𝓝 0) := by
  apply squeeze_zero (fun i => div_nonneg (s.pos _ _).le (s.radii _ _).2.2.1.le)
    _ (s.separates.comp hm)
  intro i
  exact (div_le_div_of_nonneg_left (s.pos _ _).le (s.radii _ _).1
    (s.radii _ _).2.1).trans (s.thin _ _)

end Scales

end Ricci5.Kummer.MovingCap
