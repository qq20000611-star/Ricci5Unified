import Ricci5.KummerRenderMetric
import Ricci5.KummerRenderVelocity

/-! # Classical derivatives of both physical inverse metrics -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

variable {a : Frame (Space X) Ix} {ξ : I → Field} {R : I → Y → Data (Space X) X}
  {P : Y → Pulse X I} {Z : I → Ix → Field} {b d : Sharp (Space X)}
  {F G : Y → Data (Space X) (Form (Space X))}
  {u : Y → Space X} {w : Ix → Field} {m : Ix → Ix → Field}

abbrev Inverse (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  Y → Sharp (Space X)

def actual (P : Y → Pulse X I) (B : Inverse X) (y : Y) := (P y).spatial.sharp (B y)

def Physical (P : Y → Pulse X I) (F : Y → Data (Space X) (Form (Space X)))
    (B : Inverse X) (y : Y) := ((P y).spatial.coord (spatial (F y))).Metric (actual P B y)

namespace Path
variable (h : Path a P z) {B D : Inverse X}
include h

theorem dual (f : Material a F z) (p : ∀ᶠ y in 𝓝 z, Physical P F B y) (i : Ix) :
    HasDerivAt (fun t => actual P B (slide i t z))
      (derivInv (actual P B (slide i 0 z))
        (((P z).spatial.coord (spatial (F z))).d (a.e i))) 0 := by
  apply dual_deriv _ (h.base f i)
  filter_upwards [(tends i z).eventually p] with t e using ⟨e.left,e.right⟩

theorem clean (f : Material a F z) (g : Material a G z)
    (p : ∀ᶠ y in 𝓝 z, Physical P F D y) (q : ∀ᶠ y in 𝓝 z, Physical P G B y) (i : Ix) :
    HasDerivAt (fun t => (P (slide i t z)).clean a (spatial (F (slide i t z)))
      (D (slide i t z)) (actual P B (slide i t z)))
      ((P z).cleanD a (spatial (F z)) (D z) ((P z).spatial.coord (spatial (G z)))
        (actual P B z) (a.e i)) 0 := by
  have e := traced a (h.dual f p i) (h.stripped f i) (h.dual g q i)
  simp only [slide_zero] at e
  exact e

end Path

end Ricci5.Render
