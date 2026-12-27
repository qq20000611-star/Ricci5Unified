import Ricci5.EguchiHansonLinkStar

/-! Connection to the existing metric and exterior derivative on the
actual regular Euler chart. Indices are r, θ, φ, ψ in this order. -/
noncomputable section
open Set Matrix
namespace Ricci5.EguchiHanson.Link
open PeriodForm

abbrev Two := Fin 4 → Fin 4 → ℝ

def rpull (v : ℝ) (ω : Two) : Vec := ![v*ω 0 1,v*ω 0 2,v*ω 0 3]
def apull (ω : Two) : Vec := ![ω 2 3,ω 3 1,ω 1 2]

def summand (a : ℝ) (x : Space4) (X Y Z : ℝ) : Two :=
  let e := orthCoframe a x
  fun i j =>
    X*(wedge (e 0) (e 1) i j+wedge (e 2) (e 3) i j)+
    Y*(wedge (e 0) (e 2) i j+wedge (e 3) (e 1) i j)+
    Z*(wedge (e 0) (e 3) i j+wedge (e 1) (e 2) i j)

def point (a : ℝ) (s : ℝ) (y : Angle) : Space4 := ![radial a s,y.1,y.2.1,y.2.2]

theorem point_chart {a : ℝ} (ha : 0<a) {x : ℝ × Angle} (m : x∈inside) :
    point a x.1 x.2 ∈ chart a := ⟨radial_gt ha m.1,m.2.1⟩

set_option maxHeartbeats 800000 in
theorem coframe_rows (a v X Y Z : ℝ) (x : Space4) :
    Rows (v*Real.sqrt (weights a x 0)) (Real.sqrt (weights a x 1))
      (Real.sqrt (weights a x 2)) (Real.sqrt (weights a x 3)) (Real.cos (x 1))
      (rpull v (summand a x X Y Z)) (apull (summand a x X Y Z)) := by
  refine ⟨X,Y,Z,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (config:={decide:=true}) [rpull,apull,summand,wedge,orthCoframe,coframe,
      transvection,Matrix.single] <;> ring

def FrameForm (a : ℝ) (u b : Family) : Prop :=
  ∀ x∈inside, ∃ X Y Z,
    let ω := summand a (point a x.1 x.2) X Y Z
    (fun i => u x.1 i x.2)=rpull (speed a x.1) ω ∧ (fun i => b x.1 i x.2)=apull ω

theorem FrameForm.duality {a : ℝ} {u b : Family} (h : FrameForm a u b) : Duality a u b := by
  intro x hx
  obtain ⟨X,Y,Z,hu,hb⟩ := h x hx
  dsimp only
  rw [hu,hb]
  exact coframe_rows a _ X Y Z (point a x.1 x.2)

theorem model_summand {a : ℝ} {x : Space4} (ha : 0<a) (m : x∈chart a) :
    exteriorDerivative a x=summand a x 0 0 ((a/x 0)^4) := by
  funext i j
  rw [exteriorDerivative_in_frame ha m]
  simp [summand]

end Ricci5.EguchiHanson.Link
