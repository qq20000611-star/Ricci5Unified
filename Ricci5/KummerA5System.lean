import Ricci5.KummerA5Products

/-! # Scalar principal speed, signed drift and an arbitrary finite reaction matrix -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

abbrev Solution (p : Params) (b : Pattern) (ι : Type) := ι → X p b
abbrev Forcing (p : Params) (b : Pattern) (ι : Type) := ι → Y p b
abbrev Vector (ι : Type) := ι → Jet

variable {ι : Type} {p : Params} {b : Pattern}

def fields (e : Solution p b ι) : Vector ι := fun i => (e i).raw
def values (F : Forcing p b ι) : ι → Fn := fun i => (F i).src

structure Coefficients (ι : Type) where
  A : Fn
  B : Fn
  C : ι → ι → Fn

def oddOn (p : Params) (f : Fn) := ∀ u ∈ p.strip, f (flip u) = -f u

namespace Coefficients

def defect (P : Coefficients ι) (p : Params) : Fn := fun x => P.A x - p.a

structure Compatible (P : Coefficients ι) (p : Params) (b : Pattern) : Prop where
  positive : ∀ x ∈ p.strip, 0 < P.A x
  circA : periodic p P.A
  circB : periodic p P.B
  circC : ∀ i j, periodic p (P.C i j)
  symA : b.Sym p P.A
  oddB : b ≠ .one → oddOn p P.B
  symC : ∀ i j, b.Sym p (P.C i j)

/-- On scale 1 this is the global hypothesis. On scale ρ it divides the
top-order difference by ρ² and the drift by ρ. The matrix bound is entrywise. -/
structure Size (P : Coefficients ι) (p : Params) (D : Set Point) (r M : ℝ) : Prop where
  top : Source D (P.defect p) p.α 2 r M
  drift : Source D P.B p.α 1 r M
  reaction : ∀ i j, Source D (P.C i j) p.α 0 r M

def Local (P : Coefficients ι) (p : Params) (b : Pattern) (L : ℝ) :=
  ∀ c, b.atEvent c → ∀ ⦃u⦄, Centre p c u →
    P.Size p (window p c u) (p.ρ c u) L

structure Controlled (P : Coefficients ι) (p : Params) (b : Pattern) (G L : ℝ) : Prop
    extends Compatible P p b where
  global_nn : 0 ≤ G
  local_nn : 0 ≤ L
  global : P.Size p p.strip 1 G
  nearby : P.Local p b L

variable [Fintype ι]

def perturb (P : Coefficients ι) (p : Params) (U : Vector ι) (i : ι) : Fn :=
  P.defect p * U i .zz + P.B * U i .z + ∑ j, P.C i j * U j .v

def equation (P : Coefficients ι) (U : Vector ι) (F : ι → Fn) (D : Set Point) :=
  ∀ i, ∀ x ∈ D, U i .t x =
    P.A x * U i .zz x + P.B x * U i .z x + (∑ j, P.C i j x * U j .v x) + F i x

variable {P : Coefficients ι} {U : Vector ι}

theorem perturb_apply (P : Coefficients ι) (p : Params) (U : Vector ι) (i : ι) (x : Point) :
    P.perturb p U i x = (P.A x-p.a)*U i .zz x+P.B x*U i .z x+∑ j, P.C i j x*U j .v x := by
  simp [perturb,defect,Finset.sum_apply]

theorem Compatible.circ (a : P.Compatible p b) (g : ∀ i, Classical p (U i))
    (z : ∀ i, periodic p (U i .v)) (i : ι) : periodic p (P.perturb p U i) := by
  intro t l x
  simp only [perturb_apply,a.circA t l x,a.circB t l x,a.circC _ _ t l x,
    (g _).period (z _) _ t l x]

theorem Compatible.sym (a : P.Compatible p b) (g : ∀ i, Classical p (U i))
    (z : ∀ i, b.Sym p (U i .v)) (i : ι) : b.Sym p (P.perturb p U i) := by
  intro w x h
  simp only [perturb_apply,a.symA w x h,a.oddB w x h,a.symC _ _ w x h,
    (g _).parity (z _ w) _ h,sign,one_mul,neg_one_mul,neg_mul_neg]

end Coefficients

end Ricci5.Kummer.Terminal
