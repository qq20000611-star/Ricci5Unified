import Ricci5.EguchiHansonLinkBox

/-! Forms on a link in ordered Euler variables θ, φ, ψ.
Angular two-forms are listed in cyclic order (φψ, ψθ, θφ). -/
noncomputable section
open Set MeasureTheory
namespace Ricci5.EguchiHanson.Link

abbrev Form := Fin 3 → Angle → ℝ

def dx (f : Angle → ℝ) (x : Angle) := deriv (fun t => f (t,x.2)) x.1
def dy (f : Angle → ℝ) (x : Angle) := deriv (fun t => f (x.1,t,x.2.2)) x.2.1
def dz (f : Angle → ℝ) (x : Angle) := deriv (fun t => f (x.1,x.2.1,t)) x.2.2

def exterior (u : Form) : Form :=
  ![fun x => dy (u 2) x-dz (u 1) x, fun x => dz (u 0) x-dx (u 2) x,
    fun x => dx (u 1) x-dy (u 0) x]

def dot (u v : Form) (x : Angle) := u 0 x*v 0 x+u 1 x*v 1 x+u 2 x*v 2 x

structure Regular (u : Form) : Prop where
  cont : ∀ i, ContinuousOn (u i) box
  cx : ∀ i, ContinuousOn (dx (u i)) box
  cy : ∀ i, ContinuousOn (dy (u i)) box
  cz : ∀ i, ContinuousOn (dz (u i)) box
  x : ∀ i, ∀ y∈box, HasDerivAt (fun t => u i (t,y.2)) (dx (u i) y) y.1
  y : ∀ i, ∀ y∈box, HasDerivAt (fun t => u i (y.1,t,y.2.2)) (dy (u i) y) y.2.1
  z : ∀ i, ∀ y∈box, HasDerivAt (fun t => u i (y.1,y.2.1,t)) (dz (u i) y) y.2.2
  seamY : ∀ i, ∀ t∈polar, ∀ q∈az, u i (t,2*Real.pi,q)=u i (t,0,q)
  seamZ : ∀ i, ∀ t∈polar, ∀ p∈az, u i (t,p,2*Real.pi)=u i (t,p,0)
  pole : ∀ p∈az, ∀ q∈az, ∀ t∈({0,Real.pi} : Set ℝ),
    u 1 (t,p,q)=Real.cos t*u 2 (t,p,q)

theorem Regular.cext {u : Form} (h : Regular u) (i : Fin 3) : ContinuousOn (exterior u i) box := by
  fin_cases i
  · exact (h.cy 2).sub (h.cz 1)
  · exact (h.cz 0).sub (h.cx 2)
  · exact (h.cx 1).sub (h.cy 0)

theorem cont_dot {u v : Form} (h : ∀ i, ContinuousOn (u i) box) (k : ∀ i, ContinuousOn (v i) box) :
    ContinuousOn (dot u v) box :=
  (((h 0).mul (k 0)).add ((h 1).mul (k 1))).add ((h 2).mul (k 2))

def term (D : (Angle → ℝ) → Angle → ℝ) (u v : Form) (i j : Fin 3) (x : Angle) :=
  D (u i) x*v j x+u i x*D (v j) x-(D (u j) x*v i x+u j x*D (v i) x)

theorem term_cont {D : (Angle → ℝ) → Angle → ℝ} {u v : Form} (h : Regular u) (k : Regular v)
    (cu : ∀ i, ContinuousOn (D (u i)) box) (cv : ∀ i, ContinuousOn (D (v i)) box)
    (i j) : ContinuousOn (term D u v i j) box :=
  (((cu i).mul (k.cont j)).add ((h.cont i).mul (cv j))).sub
    (((cu j).mul (k.cont i)).add ((h.cont j).mul (cv i)))

theorem divergence (u v : Form) (x : Angle) :
    dot v (exterior u) x-dot u (exterior v) x=
      term dx u v 1 2 x+term dy u v 2 0 x+term dz u v 0 1 x := by
  simp [dot,exterior,term]
  ring

end Ricci5.EguchiHanson.Link
