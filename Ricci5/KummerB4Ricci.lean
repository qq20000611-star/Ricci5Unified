import Ricci5.KummerB4Jet

/-! # The spatial Ricci operator and the derivative of the connection trace -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

def curve (A : Bi V V) (D : Tri V V) (y z : V) : Lin V V :=
  slot x => D x y z - D y x z + A x (A y z) - A y (A x z)

theorem curve_apply (A : Bi V V) (D : Tri V V) (y z x : V) :
    curve A D y z x = D x y z - D y x z + A x (A y z) - A y (A x z) := rfl

def riem (g : Jet V) (b : Sharp V) := curve (christ b g.d) (dc b g)

def ricci (a : Frame V ι) (g : Jet V) (b : Sharp V) (y z : V) :=
  a.tr (riem g b y z)

def derivInv (b : Sharp V) (A : Form V) : Sharp V :=
  -b.comp (A.comp b)

omit [FiniteDimensional ℝ V] in
theorem derivInv_apply (b : Sharp V) (A : Form V) (l : Dual V) :
    derivInv b A l = -b (A (b l)) := rfl

/-- The first two arguments specify the metric whose connection is
    subtracted. Both contraction slots use the perturbed inverse. -/
def vector (a : Frame V ι) (f : Jet V) (d : Sharp V) (g : Jet V) (b : Sharp V) :=
  a.trace b (christ b g.d - christ d f.d)

def vectorD (a : Frame V ι) (f : Jet V) (d : Sharp V) (g : Jet V) (b : Sharp V) (x : V) :=
  a.trace b (dc b g x - dc d f x) +
    a.trace (derivInv b (g.d x)) (christ b g.d - christ d f.d)

def lie (g : Jet V) (w : V) (dw : V → V) (x y : V) :=
  g.d w x y + g.val (dw x) y + g.val x (dw y)

def modified (a : Frame V ι) (f : Jet V) (d : Sharp V)
    (g : Jet V) (b : Sharp V) (x y : V) :=
  2 * ricci a g b x y - lie g (vector a f d g b) (vectorD a f d g b) x y

def residual (a : Frame V ι) (c : ℝ) (f : Jet V) (d : Sharp V)
    (g : Jet V) (b : Sharp V) (dt : Form V) (w : V) (dw : V → V) (x y : V) :=
  dt x y + c * modified a f d g b x y - lie g w dw x y

omit [FiniteDimensional ℝ V] in
theorem lie_add (g : Jet V) (w u : V) (dw du : V → V) (x y : V) :
    lie g (w+u) (dw+du) x y = lie g w dw x y + lie g u du x y := by
  simp only [lie,map_add,add_apply,Pi.add_apply]
  ring

omit [FiniteDimensional ℝ V] in
theorem lie_scale (g : Jet V) (w : V) (dw : V → V) (k : ℝ) (x y : V) :
    lie g (k • w) (k • dw) x y = k * lie g w dw x y := by
  simp only [lie,map_smul,smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem residual_standard (a : Frame V ι) (c : ℝ) (f : Jet V) (d : Sharp V)
    (g : Jet V) (b : Sharp V) (dt : Form V) (w : V) (dw : V → V) (x y : V) :
    residual a c f d g b dt w dw x y =
      dt x y + 2*c*ricci a g b x y - lie g (w + c • vector a f d g b)
        (dw + c • vectorD a f d g b) x y := by
  rw [residual,modified,lie_add,lie_scale]
  ring

theorem modified_self (a : Frame V ι) (g : Jet V) (b : Sharp V) (x y : V) :
    modified a g b g b x y = 2 * ricci a g b x y := by
  simp [modified,lie,vector,vectorD,Frame.trace]

end Ricci5.Kummer.Residual
