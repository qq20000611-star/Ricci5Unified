import Ricci5.KummerB4ProductTrace

/-! # The scalar, one-form and symmetric two-tensor blocks of the product operator -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]

def oneHess (C : Bi X X) (D : Tri X X) (u : Dual X) (d : Form X) (e : Tri X ℝ)
    (t x y : X) :=
  e t x y - d t (C x y) - u (D t x y) - (d (C t x) y - u (C (C t x) y)) -
    (d x (C t y) - u (C x (C t y)))

variable (a : Frame X ι) (g : Jet X) (b : Sharp X) (k : ℝ) (h : Jet (Space X))
local notation "G" => g.product k
local notation "R" => sharpBlock k b
local notation "Γ" => christ b g.d
local notation "D₀" => dc b g
local notation "H" => hess (christ (sharpBlock k b) (Jet.d (g.product k))) (dc (sharpBlock k b) (g.product k)) h

def scalar : Dual X := slot z => h.d (up z) axis axis
def scalarD : Form X := slot2 x y => h.dd (up x) (up y) axis axis
def covector : Dual X := slot z => h.val axis (up z)
def covectorD : Form X := slot2 x y => h.d (up x) axis (up y)
def covectorDD : Tri X ℝ := slot3 t x y => h.dd (up t) (up x) axis (up y)

theorem product_00 (t u : X) :
    H (up t) (up u) axis axis =
      scalarD h t u - scalar h (Γ t u) := by
  simp [hess_apply,gradD_apply,grad_apply,Jet.product_christ,Jet.product_dc,scalarD,scalar]

theorem product_0H (t u z : X) :
    H (up t) (up u) axis (up z) =
      oneHess Γ D₀ (covector h) (covectorD h) (covectorDD h) t u z := by
  simp [hess_apply,gradD_apply,grad_apply,Jet.product_christ,Jet.product_dc,covector,
    covectorD,covectorDD,oneHess]
  ring

def lap0 := ∑ i, (scalarD h (a.e i) (b (a.l i)) - scalar h (Γ (a.e i) (b (a.l i))))
def lap1 (z : X) := ∑ i,
  oneHess Γ D₀ (covector h) (covectorD h) (covectorDD h) (a.e i) (b (a.l i)) z

theorem lap_00 (f : ∀ x y, ricci a g b x y = 0) :
    lich a.axial G R h axis axis = k⁻¹ * h.dd axis axis axis axis + lap0 a g b h := by
  simp [lich,product_rm,product_ricci,product_rough,product_00,lap0,f]
  simp [rmAct,riem,curve_apply]

theorem lap_0H (f : ∀ x y, ricci a g b x y = 0) (z : X) :
    lich a.axial G R h axis (up z) =
      k⁻¹ * h.dd axis axis axis (up z) + lap1 a g b h z := by
  simp [lich,product_rm,product_ricci,product_rough,product_0H,lap1,f]
  simp [rmAct,riem,curve_apply]

theorem lap_HH (f : ∀ x y, ricci a g b x y = 0) (x y : X) :
    lich a.axial G R h (up x) (up y) =
      k⁻¹ * h.dd axis axis (up x) (up y) + lich a g b h.leaf x y := by
  simp [lich,product_rm,product_ricci,product_rough,vertical_hess,f]
  unfold rough; ring

end Ricci5.Kummer.Residual
