import Ricci5.KummerCapReadFamily

/-! # The physical three-mode reader on the axial circle and its lifted formula -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapRead

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open Kummer.Residual (Form)
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height)
variable {T α S t r s : ℝ} {z y : Y} {x : E} {p q i j : C2}
  {a a' : Arc} {b b' : Tip} {d d' : Bool} {c : J}

open SliceHeat
variable {ι : Type} {L : Prefixes ι T} {f : ι → Field}
  {A : Form C2} {M : ℝ}

variable [FlatShape] {H : ι → View} {D : ι → Data} {U : Tensor}
  {W : ι → Tensor} {F : View} {R : Data}

open Kummer.PeriodFrame (magnitude)
open ALE (Spin)
variable {P₀ : BaseMetric.Path}

def area (P₀ : BaseMetric.Path) (t r : ℝ) := magnitude (P₀ t (Circle.exp r))

def atLift (P₀ : BaseMetric.Path) (T S : ℝ) (b : Tip) (U : Tensor) (t r : ℝ) :=
  Recenter.drift (P₀ t (Circle.exp r)) (derivWithin (fun s => area P₀ s r) (Icc 0 T) t)
    (deriv (area P₀ t) r) (deriv (deriv (area P₀ t)) r)
    (BoltFrame.material (field S b U t r)) (BoltFrame.material (slope (field S b U) t r))

def moment (P₀ : BaseMetric.Path) (T S : ℝ) (U : Tensor) (b : Tip) (t : ℝ) (y : Circle) :=
  atLift P₀ T S b U t (y:ℂ).arg

omit [FlatShape] in
theorem through {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X}
    (k : ∀ u v, Circle.exp u = Circle.exp v → f u = f v) (r s : ℝ)
    (e : Circle.exp r = Circle.exp s) : deriv f r = deriv f s := by
  have g : (fun x => f (x + (s-r))) = f := by
    funext x
    apply k
    rw [Circle.exp_add,Circle.exp_sub,e,div_self',mul_one]
  simpa only [g,show r + (s-r) = s by ring] using deriv_comp_add_const f (s-r) r

theorem moment_exp (fit : Collar.Fits S) (P₀ : BaseMetric.Path) (T : ℝ)
    (U : Tensor) (b : Tip) (t r : ℝ) :
    moment P₀ T S U b t (Circle.exp r) = atLift P₀ T S b U t r := by
  let s := ((Circle.exp r):ℂ).arg
  have e : Circle.exp s = Circle.exp r := Circle.exp_arg _
  have a (u v : ℝ) (h : Circle.exp u = Circle.exp v) : area P₀ t u = area P₀ t v := by
    rw [area,area,h]
  have q : (fun j => area P₀ j s) = (fun j => area P₀ j r) := by
    funext j
    rw [area,area,e]
  have c : slope (field S b U) t s = slope (field S b U) t r := by
    funext d p
    exact through (f:=fun u => field S b U t u d p)
      (fun _ _ h => by rw [circle fit b U t h]) _ _ e
  change atLift P₀ T S b U t s = _
  rw [atLift,atLift,q,through a _ _ e,through (through a) _ _ e,circle fit b U t e,c,e]

end Ricci5.CapRead
