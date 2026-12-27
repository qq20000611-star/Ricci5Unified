import Ricci5.KummerA3Extraction
import Ricci5.KummerA3Transport
import Ricci5.KummerA3Growth

/-! # Complete-core blow-up without an assumed limit of solutions -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open MeasureTheory CapHeat
open Ricci5.CapMoments
namespace Core
variable {N : Type*} [MeasurableSpace N]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MetricSpace N] [BorelSpace N] [SecondCountableTopology N]
variable {a : End N} {T t c : ℝ}
variable {M : Operator a E}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {b : Atlas N W E} {J : Set ℝ} {g : ℝ × ℝ × N → W}
variable {σ B : ℝ}
variable {D : ℕ → Type*} {p : Probe D} {d : ∀ n, D n} {φ : ℕ → ℕ}

structure Weighted (a : End N) (c : b.Windows p J) (σ : ℝ) where
  B : ℝ
  constant : 0 ≤ B
  unit : ∀ t ∈ J, ∀ z x, ∀ᶠ n in atTop, ∀ v,
    ‖b.u (c.jet n v (t,z,x))‖ ≤ B * a.R x ^ (-σ)

namespace Weighted

omit [BorelSpace N] [SecondCountableTopology N] in
theorem growth {c : b.Windows p J} (w : Weighted a c σ) (hm : StrictMono φ)
    (h : c.Converges d φ g) : Growth a b J g σ w.B := by
  intro t ht z x
  exact le_of_tendsto (h.read b.u ht z x).norm
    ((hm.tendsto_atTop.eventually (w.unit t ht z x)).mono fun n hn => hn (d (φ n)))

/-- A material time reparametrization may fix the initial face exactly.
    Uniform smallness there also suffices if the collapsed slab has zero depth. -/
def Initial {s : ℝ} (c : b.Windows p (Icc s 0)) :=
  ∀ z x, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ v, ‖b.u (c.jet n v (s,z,x))‖ ≤ ε

variable [ProperSpace W]

omit [BorelSpace N] in
theorem stopped {s : ℝ} {c : b.Windows p (Icc s 0)} (w : Weighted a c σ)
    (pos : 0 < σ) (exhaust : ∀ r, IsCompact {x | a.R x ≤ r}) (init : Initial c) : p.Vanish := by
  intro v hv
  obtain ⟨ψ,u,hm,h⟩ := c.extract v
  change c.Converges v ψ u at h
  have hs := c.origin.1
  have zero (z x) : b.u (u (s,z,x)) = 0 := by
    apply norm_le_zero_iff.mp
    apply le_of_forall_pos_le_add
    intro ε he
    rw [zero_add]
    exact le_of_tendsto (h.read b.u (show s ∈ Icc s 0 from ⟨le_rfl,hs⟩) z x).norm
      ((hm.tendsto_atTop.eventually (init z x ε he)).mono fun n hn => hn (v (ψ n)))
  exact ⟨ψ,hm,h.mark hm ((w.growth hm h).finite hs pos w.constant exhaust
    (h.caloric hm hv) zero _ _)⟩

theorem eternal [a.μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    {c : b.Windows p (Iic 0)} (w : Weighted a c σ) (pos : 0 < σ) (i : Interior b M σ)
    (k : Kernel M σ ι)
    (tests : ∀ j, Transport a (k.Z j) σ
      (fun n v x => b.u (c.jet n v (0,0,x))) p.free) : p.Vanish := by
  intro v hv
  obtain ⟨ψ,u,hm,h⟩ := c.extract v
  change c.Converges v ψ u at h
  refine ⟨ψ,hm,h.mark hm (i.ancient (h.caloric hm hv) (w.growth hm h) k pos w.constant ?_ _ _)⟩
  exact fun j => (tests j).orthogonal pos hv.projected hm
    (h.read b.u (show (0:ℝ) ∈ Iic 0 from mem_Iic.mpr le_rfl) 0)

end Weighted

/-- The alternative concerns charts and estimates for the unit ball.
    The complete core, its bundle and its modes can depend on the
    chosen subsequence of evaluation points. -/
inductive Comparison (p : Probe D) (σ : ℝ) : Prop
  | stopped {N W E : Type} [MeasurableSpace N] [MetricSpace N]
      [BorelSpace N] [SecondCountableTopology N] [NormedAddCommGroup W] [NormedSpace ℝ W]
      [ProperSpace W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {a : End N} {b : Atlas N W E}
      {s : ℝ} (c : b.Windows p (Icc s 0)) (w : Weighted a c σ)
      (exhaust : ∀ r, IsCompact {x | a.R x ≤ r}) (init : Weighted.Initial c)
  | eternal {N W E : Type} [MeasurableSpace N] [MetricSpace N]
      [BorelSpace N] [SecondCountableTopology N] [NormedAddCommGroup W] [NormedSpace ℝ W]
      [ProperSpace W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {a : End N} {b : Atlas N W E}
      [a.μ.IsOpenPosMeasure] {ι : Type} [Fintype ι]
      (c : b.Windows p (Iic 0)) (w : Weighted a c σ)
      {M : Operator a E} (i : Interior b M σ) (k : Kernel M σ ι)
      (tests : ∀ j, Transport a (k.Z j) σ
        (fun n v x => b.u (c.jet n v (0,0,x))) p.free)

theorem Comparison.vanish (m : Comparison p σ) (pos : 0 < σ) : p.Vanish := by
  cases m with
  | stopped c w ex init => exact w.stopped pos ex init
  | eternal c w i k tests => exact w.eternal pos i k tests

end Core
end Ricci5.Kummer.MovingCap
