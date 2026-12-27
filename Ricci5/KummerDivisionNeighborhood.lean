import Ricci5.KummerDivisionProduct

/-! # The product estimate near any fixed transverse scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Division

open MeasureTheory Metric
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {t : ℝ} {f : E × ℝ → V}

variable {F G : Box E → ℝ}

def Factors (f g : E → ℝ) (x : E) : Prop :=
  ∃ h : E → ℝ, ContDiffAt ℝ ∞ h x ∧ ∀ᶠ p in 𝓝 x, f p = g p * h p

variable [FiniteDimensional ℝ E]

theorem local_product {b : ℝ} (u : ContDiffAt ℝ ∞ G ((x,b),0))
    (k : ∀ᶠ p in 𝓝 ((x,b),(0:ℝ)), F p = p.2^2 * G p)
    (v : ∀ᶠ p in 𝓝 (x,(0:ℝ)), F (pin p) = 0)
    (w : ∀ p, F p = F (neg p)) :
    Factors F (fun p => p.2^2 * p.1.2^2) ((x,b),0) := by
  by_cases d : b = 0
  · subst b
    exact ⟨product G,rectangle u k v (Eventually.of_forall w)⟩
  refine ⟨fun p => G p / p.1.2^2,u.div (contDiffAt_fst.snd.pow 2) (pow_ne_zero _ d),?_⟩
  filter_upwards [k,continuousAt_fst.snd.eventually_ne d] with p l r
  rw [l,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ r)]

end Ricci5.Division
