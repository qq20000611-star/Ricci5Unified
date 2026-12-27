import Ricci5.KummerB2Germ
import Ricci5.KummerBianchiProfile

/-! # Smooth Ricci-flat deformations and their velocities -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

abbrev Family := ℝ → X → Mx
def coeff (f : Family) (i j : IX) (t : ℝ) (z : X) := f t z i j
def gamma (f : Family) (k i j : IX) (t : ℝ) (z : X) := Γ (f t) z k i j
def RF (g : X → Mx) (x : X) := ∀ i j, fibreRicci g x i j = 0

structure Vary (g T : X → Mx) (f : Family) (x : X) : Prop where
  base : f 0 = g
  smooth : ∀ i j, Smooth (coeff f i j) (0,x)
  positive : ∀ᶠ z : TX in 𝓝 (0,x), (f z.1 z.2).PosDef
  flat : ∀ᶠ z : TX in 𝓝 (0,x), RF (f z.1) z.2
  velocity : ∀ᶠ y in 𝓝 x, ∀ i j, HasDerivAt (fun t => f t y i j) (T y i j) 0

def Deform (g T : X → Mx) (x : X) := ∃ f, Vary g T f x

theorem TX_at {P : TX → Prop} {t : ℝ} (a : ∀ᶠ z in 𝓝 (t,x), P z) :
    ∀ᶠ y in 𝓝 x, P (t,y) :=
  (continuousAt_const.prodMk_nhds continuousAt_id).eventually a

theorem TX_time {P : TX → Prop} {t : ℝ} (a : ∀ᶠ z in 𝓝 (t,x), P z) :
    ∀ᶠ r in 𝓝 t, P (r,x) :=
  (continuousAt_id.prodMk_nhds continuousAt_const).eventually a

variable {f : Family}
namespace Vary
variable (v : Vary g T f x)
include v

theorem near : ∀ᶠ y in 𝓝 x, Vary g T f y := by
  have s : ∀ᶠ y in 𝓝 x, ∀ i j, Smooth (coeff f i j) (0,y) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => TX_at (v.smooth i j).near
  filter_upwards [s,TX_at (eventually_eventually_nhds.mpr v.positive),
    TX_at (eventually_eventually_nhds.mpr v.flat),
    eventually_eventually_nhds.mpr v.velocity] with y a b c d
  exact ⟨v.base,a,b,c,d⟩

theorem regular : ∀ᶠ z : TX in 𝓝 (0,x), RegularAt (f z.1) z.2 := by
  have s : ∀ᶠ z : TX in 𝓝 (0,x), ∀ i j, Smooth (coeff f i j) z :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (v.smooth i j).near
  filter_upwards [s,eventually_eventually_nhds.mpr v.positive] with z a b
  exact ⟨TX_at b,fun i j => (a i j).fixed.of_le (by simp)⟩

theorem reg : RegularAt g x := by
  rw [← v.base]
  exact v.regular.self_of_nhds

theorem ricci : RF g x := by
  rw [← v.base]
  exact v.flat.self_of_nhds

theorem tensor : MatC ∞ T x := by
  intro i j
  apply (v.smooth i j).temporal.fixed.congr_of_eventuallyEq
  exact v.velocity.mono fun y b => (b i j).deriv.symm

theorem symm : (T x)ᵀ = T x := by
  ext i j
  have e : (fun t => f t x i j) =ᶠ[𝓝 0] fun t => f t x j i :=
    (TX_time v.positive).mono fun _ k => real_metric_symm k _ _
  exact (v.velocity.self_of_nhds j i).unique
    ((v.velocity.self_of_nhds i j).congr_of_eventuallyEq e.symm)

theorem christoffel_smooth [FlatShape] (k i j) : Smooth (gamma f k i j) (0,x) := by
  have s : ∀ᶠ z : TX in 𝓝 (0,x), ∀ l m, Smooth (coeff f l m) z :=
    eventually_all.mpr fun l => eventually_all.mpr fun m => (v.smooth l m).near
  filter_upwards [s,v.positive] with z a b
  have inv := RealGeometry.profile_inverse_smooth (A:=fun y : TX => f y.1 y.2)
    (fun l m => (a l m).at_point) b.det_pos.ne'
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
    (inv k l).mul ((((a j l).spatial i).at_point.add
      ((a i l).spatial j).at_point).sub ((a i j).spatial l).at_point))
end Vary

end Local
end Ricci5.Kummer.AxialGauge
