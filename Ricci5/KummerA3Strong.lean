import Ricci5.KummerA3Radius

/-! # Strong derivatives from fibrewise decay on any complete core -/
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

structure PowerField (a : End N) (E : Type*) [NormedAddCommGroup E] (T : ℝ) where
  val : Profile N E
  σ : ℝ
  C : ℝ
  exponent : 0<σ
  constant : 0≤C
  continuous : ∀ t≤T, ∀ z, Continuous (val t z)
  decay : ∀ t≤T, ∀ z x, ‖val t z x‖≤envelope a σ C x

namespace PowerField

omit [InnerProductSpace ℝ E] [BorelSpace N] [SecondCountableTopology N] in
theorem major (w : PowerField a E T) :
    MemLp (envelope a w.σ w.C) 2 (a.μ) :=
  envelope_integrable a w.exponent w.constant

omit [InnerProductSpace ℝ E] in
theorem square (w : PowerField a E T) (ht : t≤T) (z) :
    MemLp (w.val t z) 2 (a.μ) :=
  (w.major).of_le (w.continuous t ht z).aestronglyMeasurable
    (ae_of_all _ fun x => (w.decay t ht z x).trans (le_abs_self _))

def asLp (w : PowerField a E T) (t z : ℝ) : Lp E 2 a.μ :=
  if h : t≤T then (w.square h z).toLp _ else 0

omit [InnerProductSpace ℝ E] in
theorem rep (w : PowerField a E T) (ht : t≤T) (z) :
    w.val t z=ᵐ[a.μ] w.asLp t z := by
  rw [asLp,dite_eq_left ht]
  exact (w.square ht z).coeFn_toLp.symm

def bound (w : PowerField a E T) :=
  ∫ x, ‖envelope a w.σ w.C x‖^2 ∂a.μ

theorem norm_bound (w : PowerField a E T) (ht : t≤T) (z : ℝ) :
    ‖w.asLp t z‖^2≤w.bound := by
  rw [norm_sq_of_rep (w.rep ht z)]
  have p := w.square ht z
  have q := w.major
  apply integral_mono ((memLp_two_iff_integrable_sq_norm p.aestronglyMeasurable).mp p)
    ((memLp_two_iff_integrable_sq_norm q.aestronglyMeasurable).mp q)
  exact fun x => pow_le_pow_left₀ (norm_nonneg _) ((w.decay t ht z x).trans (le_abs_self _)) _

end PowerField

namespace PowerField

theorem strong_time (w d : PowerField a E T)
    (h : ∀ t≤T, ∀ z x, HasDerivWithinAt (fun r => w.val r z x) (d.val t z x) (Iic T) t)
    (ht : t≤T) (z : ℝ) :
    HasDerivWithinAt (fun r => w.asLp r z) (d.asLp t z) (Iic T) t :=
  strong_derivWithin (f:=fun t => w.val t z) (d:=fun t => d.val t z)
    (convex_Iic T) ht (d.major) (fun _ m => w.rep m z) (d.rep ht z)
    (fun _ m => h _ m z) (fun _ m => d.decay _ m z)

theorem strong_axial (w d : PowerField a E T)
    (h : ∀ t≤T, ∀ z x, HasDerivAt (fun r => w.val t r x) (d.val t z x) z)
    (ht : t≤T) (z : ℝ) : HasDerivAt (w.asLp t) (d.asLp t z) z :=
  hasDerivWithinAt_univ.mp <| strong_derivWithin (f:=w.val t) (d:=d.val t)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ z) (d.major)
    (fun r _ => w.rep ht r) (d.rep ht z) (fun r _ x => (h t ht r x).hasDerivWithinAt)
    (fun r _ => d.decay t ht r)

theorem strong_cont (w : PowerField a E T)
    (h : ∀ x, ContinuousOn (fun p : ℝ × ℝ => w.val p.1 p.2 x) (Iic T ×ˢ univ)) :
    ContinuousOn (w.asLp).uncurry (Iic T ×ˢ univ) := by
  intro p m
  refine strong_dominated (f:=fun r : ℝ × ℝ => w.val r.1 r.2) (w.major) ?_
    (w.rep m.1 p.2) ?_ (ae_of_all _ fun x => h x p m)
  · filter_upwards [self_mem_nhdsWithin] with r u
    exact w.rep u.1 r.2
  · filter_upwards [self_mem_nhdsWithin] with r u
    exact ae_of_all _ (w.decay _ u.1 r.2)

def past (w d : PowerField a E T) (t z : ℝ) :=
  extendPast T (fun s => w.asLp s z) (fun s => d.asLp s z) t

theorem past_eq (w d : PowerField a E T) (ht : t≤T) (z : ℝ) :
    w.past d t z=w.asLp t z := extendPast_eq ht _ _

theorem past_deriv (w d : PowerField a E T)
    (h : ∀ t≤T, ∀ z x, HasDerivWithinAt (fun r => w.val r z x) (d.val t z x) (Iic T) t)
    (ht : t≤T) (z : ℝ) :
    HasDerivAt (fun r => w.past d r z) (d.asLp t z) t :=
  extendPast_deriv (fun _ m => w.strong_time d h m z) ht
end PowerField

end Core
end Ricci5.Kummer.MovingCap
