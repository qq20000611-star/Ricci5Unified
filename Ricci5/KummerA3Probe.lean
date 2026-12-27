import Ricci5.KummerA3Taylor

/-! # Pointed sequences of unit sections and convergence of the local coefficients -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

/-- The probe family contains all sections in the unit ball, including
    those with nonzero moments and large image. Y measures Pu. -/
structure Probe (D : ℕ → Type*) where
  Y : ∀ n, D n → ℝ
  value : ∀ n, D n → ℝ
  nonneg : ∀ n d, 0 ≤ value n d
  free : ∀ n, D n → Prop

variable {D : ℕ → Type*} {p : Probe D} {d : ∀ n, D n} {φ : ℕ → ℕ}
def Probe.sub (p : Probe D) (ψ : ℕ → ℕ) : Probe (D ∘ ψ) :=
  ⟨fun n => p.Y (ψ n),fun n => p.value (ψ n),fun n => p.nonneg (ψ n),fun n => p.free (ψ n)⟩

structure Null (p : Probe D) (d : ∀ n, D n) : Prop where
  projected : ∀ n, p.free n (d n)
  small : Tendsto (fun n => p.Y n (d n)) atTop (𝓝 0)

theorem Null.sub (h : Null p d) (hm : StrictMono φ) :
    Null (p.sub φ) (fun n => d (φ n)) :=
  ⟨fun n => h.projected (φ n),h.small.comp hm.tendsto_atTop⟩

def Probe.Vanish (p : Probe D) : Prop := ∀ d : ∀ n, D n, Null p d →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => p.value (φ n) (d (φ n))) atTop (𝓝 0)

theorem Probe.Vanish.of_sub (hm : StrictMono φ) (h : (p.sub φ).Vanish) : p.Vanish := by
  intro v hv
  obtain ⟨ψ,hψ,lim⟩ := h _ (hv.sub hm)
  exact ⟨φ ∘ ψ,hm.comp hψ,lim⟩

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Coefficients (p : Probe D) (jet : ∀ n, D n → W) (H : W → E) where
  op : ℕ → W →L[ℝ] E
  model : W →L[ℝ] E
  freezes : Tendsto op atTop (𝓝 model)
  identifies : ∀ w, model w = H w
  image : ∃ K : ℝ, ∀ᶠ n in atTop, ∀ v, ‖op n (jet n v)‖ ≤ K * p.Y n v

theorem Coefficients.zero {jet : ∀ n, D n → W} {H : W → E} {v : W}
    (a : Coefficients p jet H) (h : Null p d) (hm : StrictMono φ)
    (lim : Tendsto (fun n => jet (φ n) (d (φ n))) atTop (𝓝 v)) :
    H v = 0 := by
  obtain ⟨K,bound⟩ := a.image
  rw [←a.identifies]
  have c : Continuous (fun x : (W →L[ℝ] E) × W => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  have lt := ((c.tendsto _).comp ((a.freezes.comp hm.tendsto_atTop).prodMk_nhds lim)).norm
  have rt := (h.small.comp hm.tendsto_atTop).const_mul K
  have le := le_of_tendsto_of_tendsto lt rt
    ((hm.tendsto_atTop.eventually bound).mono fun n hn => hn (d (φ n)))
  simpa [Function.comp_def] using le
end Ricci5.Kummer.MovingCap
