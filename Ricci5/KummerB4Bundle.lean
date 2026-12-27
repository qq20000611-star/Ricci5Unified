import Ricci5.KummerB4Frame

/-! # Bundling multilinear contractions -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def bundle2 (f : V → V → E)
    (ax : ∀ x y h, f (x+h) y = f x y + f h y)
    (sx : ∀ x y (r : ℝ), f (r • x) y = r • f x y)
    (ay : ∀ x y h, f x (y+h) = f x y + f x h)
    (sy : ∀ x y (r : ℝ), f x (r • y) = r • f x y) : Bi V E :=
  bundle (fun x => bundle (fun y => f x y)
      (by intro y h; exact ay x y h)
      (by intro r y; exact sy x y r))
      (by intro x h; ext y; exact ax x y h)
      (by intro r x; ext y; exact sx x y r)

@[simp] theorem bundle2_apply (f : V → V → E)
    (ax sx ay sy) (x y : V) :
    bundle2 f ax sx ay sy x y = f x y := rfl

macro "slot2 " x:ident y:ident " => " e:term : term =>
  `(bundle2 (fun $x $y => $e) (by slots) (by slots) (by slots) (by slots))

def bundle3 (f : V → V → V → E)
    (ax : ∀ x y z h, f (x+h) y z = f x y z + f h y z)
    (sx : ∀ x y z (r : ℝ), f (r • x) y z = r • f x y z)
    (ay : ∀ x y z h, f x (y+h) z = f x y z + f x h z)
    (sy : ∀ x y z (r : ℝ), f x (r • y) z = r • f x y z)
    (az : ∀ x y z h, f x y (z+h) = f x y z + f x y h)
    (sz : ∀ x y z (r : ℝ), f x y (r • z) = r • f x y z) : Tri V E :=
  bundle (fun x => bundle (fun y => bundle (fun z => f x y z)
      (by intro z h; exact az x y z h)
      (by intro r z; exact sz x y z r))
      (by intro y h; ext z; exact ay x y z h)
      (by intro r y; ext z; exact sy x y z r))
      (by intro x h; ext y z; exact ax x y z h)
      (by intro r x; ext y z; exact sx x y z r)

@[simp] theorem bundle3_apply (f : V → V → V → E)
    (ax sx ay sy az sz) (x y z : V) :
    bundle3 f ax sx ay sy az sz x y z = f x y z := rfl

macro "slot3 " x:ident y:ident z:ident " => " e:term : term =>
  `(bundle3 (fun $x $y $z => $e) (by slots) (by slots) (by slots) (by slots) (by slots) (by slots))

def bundle4 (f : V → V → V → V → E)
    (ax : ∀ x y z t h, f (x+h) y z t = f x y z t + f h y z t)
    (sx : ∀ x y z t (r : ℝ), f (r • x) y z t = r • f x y z t)
    (ay : ∀ x y z t h, f x (y+h) z t = f x y z t + f x h z t)
    (sy : ∀ x y z t (r : ℝ), f x (r • y) z t = r • f x y z t)
    (az : ∀ x y z t h, f x y (z+h) t = f x y z t + f x y h t)
    (sz : ∀ x y z t (r : ℝ), f x y (r • z) t = r • f x y z t)
    (aT : ∀ x y z t h, f x y z (t+h) = f x y z t + f x y z h)
    (st : ∀ x y z t (r : ℝ), f x y z (r • t) = r • f x y z t) : Quad V E :=
  bundle (fun x => bundle (fun y => bundle (fun z => bundle (fun t => f x y z t)
      (by intro t h; exact aT x y z t h)
      (by intro r t; exact st x y z t r))
      (by intro z h; ext t; exact az x y z t h)
      (by intro r z; ext t; exact sz x y z t r))
      (by intro y h; ext z t; exact ay x y z t h)
      (by intro r y; ext z t; exact sy x y z t r))
      (by intro x h; ext y z t; exact ax x y z t h)
      (by intro r x; ext y z t; exact sx x y z t r)

@[simp] theorem bundle4_apply (f : V → V → V → V → E)
    (ax sx ay sy az sz aT st) (x y z t : V) :
    bundle4 f ax sx ay sy az sz aT st x y z t = f x y z t := rfl

macro "slot4 " x:ident y:ident z:ident t:ident " => " e:term : term =>
  `(bundle4 (fun $x $y $z $t => $e) (by slots) (by slots) (by slots) (by slots) (by slots) (by slots) (by slots) (by slots))

end Ricci5.Kummer.Residual
