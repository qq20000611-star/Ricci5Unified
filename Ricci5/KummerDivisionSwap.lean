import Ricci5.KummerDivisionExtension

/-! # Zeros and parity of the first smooth quotient -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Division

open MeasureTheory Metric
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E} {t : ℝ} {f : E × ℝ → V}

abbrev Box (E : Type) := (E × ℝ) × ℝ
variable {F G : Box E → ℝ}

def swap (p : Box E) : Box E := ((p.1.1,p.2),p.1.2)
def neg (p : Box E) : Box E := ((p.1.1,-p.1.2),p.2)
def pin (p : E × ℝ) : Box E := ((p.1,0),p.2)

theorem zero_quot (u : ContDiffAt ℝ ∞ G ((x,0),0))
    (k : ∀ᶠ p in 𝓝 ((x,(0:ℝ)),(0:ℝ)), F p = p.2^2 * G p)
    (v : ∀ᶠ p in 𝓝 (x,(0:ℝ)), F (pin p) = 0) :
    ∀ᶠ p in 𝓝 (x,(0:ℝ)), G (pin p) = 0 := by
  have r : ContDiffAt ℝ ∞ pin (x,0) := by unfold pin; fun_prop
  have a : ContDiffAt ℝ ∞ (fun p => G (pin p)) (x,0) := u.comp (f:=pin) _ r
  refine extend a (contDiffAt_const (c:=(0:ℝ))) ?_
  filter_upwards [v,r.continuousAt.tendsto.eventually k] with p h d
  intro t
  exact (mul_eq_zero.mp (d.symm.trans h)).resolve_left (pow_ne_zero _ t)

theorem even_quot (u : ContDiffAt ℝ ∞ G ((x,0),0))
    (k : ∀ᶠ p in 𝓝 ((x,(0:ℝ)),(0:ℝ)), F p = p.2^2 * G p)
    (v : ∀ᶠ p in 𝓝 ((x,(0:ℝ)),(0:ℝ)), F p = F (neg p)) :
    ∀ᶠ p in 𝓝 ((x,(0:ℝ)),(0:ℝ)), G p = G (neg p) := by
  have r : ContDiffAt ℝ ∞ neg ((x,0),0) := by unfold neg; fun_prop
  have e : neg ((x,0),0) = ((x,0),0) := by simp [neg]
  have a : ContDiffAt ℝ ∞ (fun p => G (neg p)) ((x,0),0) :=
    (show ContDiffAt ℝ ∞ G (neg ((x,0),0)) by rwa [e]).comp _ r
  have l := r.continuousAt.tendsto
  rw [e] at l
  refine extend u a ?_
  filter_upwards [k,l.eventually k,v] with p h w s
  intro t
  exact mul_left_cancel₀ (pow_ne_zero 2 t) (h.symm.trans (s.trans w))

end Ricci5.Division
