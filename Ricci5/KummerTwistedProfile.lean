import Ricci5.KummerTwistedMetric

/-! # A smooth positive profile on every rescaled annulus -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Twisted

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open Mark Collar
variable [FlatShape] {x y : E} {t r a b S T α η : ℝ} {q w : C2} {v u : Spin} {z : Y}

variable {p : Rotation} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → Rotation} {c : V → ℝ} {A B : V → C2} {l : V}

open ProductAtlas
open BaseMetric (stack lateral)
open Horizon (State packet pair)
open Outside (Above ρ)
open AtlasHeat Parametrix Cylinder Upgrade
variable {b₀ : Tip} {m : E}

abbrev Param := Rotation × ℝ × C2

def shape (P : Param) (x : E) :=
  stack (shell (P.2.1^2*magnitude P.1.1) P.1 (P.2.2 + lateral x))

theorem definite (h : Band v) (k : 0 < flatNorm (q+lateral x)) (η t : ℝ) :
    (ProductAtlas.sq (shape ((v,η),t,q) x)).PosDef := by
  apply BaseMetric.definite_iff.mp
  exact BaseMetric.stack_pos (symmetric _ _ _) (positive (p:=(v,η)) h
    (mul_nonneg (sq_nonneg t) h.pos.le) k)

theorem regular_shape (h : Band v) (k : 0 < flatNorm (q+lateral x)) (η t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry shape) (((v,η),t,q),x) := by
  let F := fun p : Param × E => p.1.1
  let Q := fun p : Param × E => p.1.2.2 + lateral p.2
  let b := fun p : Param × E => p.1.2.1^2*magnitude p.1.1.1
  let y : Param × E := (((v,η),t,q),x)
  have g : ContDiffAt ℝ ∞ (fun p : Param × E => magnitude p.1.1.1) y :=
    (ALE.regular.area h.1).comp y (f:=fun p => p.1.1.1) (by fun_prop)
  have l : ContDiffAt ℝ ∞ b y := (show ContDiffAt ℝ ∞ (fun p : Param × E => p.1.2.1^2)
    y by fun_prop).mul g
  have u := smooth (f:=F) (A:=Q) (l:=y) h k (by unfold F; fun_prop)
    (by unfold Q lateral; fun_prop) l
  apply contDiffAt_pi.mpr
  exact fun j => BaseMetric.stack_smooth u j

def fixed (P : Param) (z : Y) := pair (shape P) z.2
def limitLaw (P : Param) := Tracking.law (fixed P)

theorem elliptic (h : Band v) (k : 0 < flatNorm (q+lateral z.2)) (η t : ℝ) :
    pos (limitLaw ((v,η),t,q)) z := by
  have u : ContDiffAt ℝ ∞ (shape ((v,η),t,q)) z.2 :=
    (regular_shape h k η t).comp (f:=fun y => (((v,η),t,q),y)) _
      (contDiffAt_const.prodMk contDiffAt_id)
  exact Tracking.elliptic (Q:=fixed ((v,η),t,q)) u (definite h k _ _) rfl

end Ricci5.Twisted
